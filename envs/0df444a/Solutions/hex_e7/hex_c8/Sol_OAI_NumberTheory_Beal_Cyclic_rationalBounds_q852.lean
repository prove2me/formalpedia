-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Cyclic.rationalBounds_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:35:49.398379+00:00
-- url     : https://prove2.me/submissions/88ddc1c8-5bbf-49e1-9916-3f52b4a37690

import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.IsAlgClosed.Basic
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
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6f.hex_74.Def_OAIQ852BL005
import Definitions.hex_56.hex_61.Def_OAIQ852BL008
import Theorems.hex_9f.hex_66.Thm_OAI_NumberTheory_Beal_Cyclic_Fiber_valid_three_q852
import Theorems.hex_be.hex_37.Thm_OAI_NumberTheory_Beal_PrimitiveSum_bac_q852
import Theorems.hex_09.hex_6d.Thm_OAI_NumberTheory_Beal_PrimitiveSum_cab_q852

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Cover
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

namespace Shape

-- q852 port: named copy of Lean's auxiliary `delta._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `weightLog._proof_3` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 11) (instOfNatNat (nat_lit 11)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `weightLog._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `weightLog._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

end Shape

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Global
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

-- q852 port: named copy of Lean's auxiliary `budget._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_PrimeSum
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Convenience lemmas for prime sums and valuations. -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Function

namespace HasPrimeSum

variable {f g : Nat.Primes → ℝ} {x y : ℝ}

lemma zero : HasPrimeSum (fun _ => 0) 0 :=
  ⟨hasFiniteSupport_zero, by simp [primeSum]⟩

lemma add (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p + g p) (x + y) := by
  refine ⟨h.fin.add k.fin, ?_⟩
  rw [← h.eq, ← k.eq]
  simp only [primeSum, add_mul]
  exact finsum_add_distrib (h.fin.mul_left _) (k.fin.mul_left _)

lemma neg (h : HasPrimeSum f x) : HasPrimeSum (fun p => -f p) (-x) := by
  refine ⟨h.fin.neg, ?_⟩
  rw [← h.eq]
  simp only [primeSum, neg_mul, finsum_neg_distrib]

lemma sub (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p - g p) (x - y) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma const_mul (r : ℝ) (h : HasPrimeSum f x) :
    HasPrimeSum (fun p => r * f p) (r * x) := by
  refine ⟨h.fin.mul_right (fun _ => r), ?_⟩
  rw [← h.eq]
  simp only [primeSum, mul_assoc, ← mul_finsum]

lemma div_const (h : HasPrimeSum f x) (r : ℝ) :
    HasPrimeSum (fun p => f p / r) (x / r) := by
  simpa only [div_eq_inv_mul] using h.const_mul r⁻¹

lemma factorization (n : ℕ) :
    HasPrimeSum (fun p => (n.factorization p.val : ℝ)) (log n) := by
  constructor
  · exact (n.factorization.hasFiniteSupport.comp (g := fun a : ℕ => (a : ℝ)) (by simp))
      |>.comp_of_injective (g := fun p : Nat.Primes => p.val) Subtype.val_injective
  · rw [log_nat_eq_sum_factorization]
    refine (finsum_subtype_eq_finsum_cond (f := fun p => (n.factorization p : ℝ) * log p)
      Nat.Prime).trans (finsum_cond_eq_sum_of_cond_iff _ ?_)
    intro p hp
    have ne : n.factorization p ≠ 0 := by intro h; simp [h] at hp
    exact iff_of_true (by by_contra h; exact ne (Nat.factorization_eq_zero_of_not_prime n h))
      (Finsupp.mem_support_iff.mpr ne)

lemma single {p : ℕ} (hp : p.Prime) (x : ℝ) :
    HasPrimeSum (fun q => if q.val = p then x else 0) (x * log p) := by
  let r : Nat.Primes := ⟨p, hp⟩
  have ne (q : Nat.Primes) (h : q ≠ r) : q.val ≠ p := fun e => h (Subtype.ext e)
  constructor
  · refine (Set.finite_singleton r).subset ?_
    intro q h
    by_contra e
    exact h (ite_eq_right (ne q (by simpa using e)))
  · rw [primeSum, finsum_eq_single _ r]
    · simp [r]
    · exact fun q h => by simp [ne q h]

lemma one {p : ℕ} (hp : p.Prime) :
    HasPrimeSum (fun q => if q.val = p then 1 else 0) (log p) := by
  simpa only [one_mul] using single hp 1

lemma two : HasPrimeSum (fun q => if q.val = 2 then 1 else 0) (log 2) := by
  simpa only [Nat.cast_ofNat] using one Nat.prime_two

lemma three : HasPrimeSum (fun q => if q.val = 3 then 1 else 0) (log 3) := by
  simpa only [Nat.cast_ofNat] using one Nat.prime_three

end HasPrimeSum

variable {p : ℕ} [hp : Fact p.Prime] {x : PadicAlgCl p} {c d : ℝ}

lemma _root_.OAI.NumberTheory.Beal.VExact.padVal (h : VExact p x c) : padVal x = c := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [Cyclic.padVal, h, log_rpow (by linarith), neg_mul, neg_neg,
      mul_div_cancel_right₀ _ (log_pos hp').ne']

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Local
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

-- q852 port: named copy of Lean's auxiliary `vd._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Score
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

theorem score_scale (q σ c d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score q σ (t*c) (t*d) = t * score q σ c d := by
  unfold score
  rw [show t*d * (2*(t*c)-t*d) = t^2 * (d * (2*c-d)) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

theorem score_scale_one (q σ d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score q σ t (t*d) = t * score q σ 1 d := by
  simpa using score_scale q σ 1 d ht

theorem Local.scaled {s : Shape} {p : Nat.Primes} {q : ℝ} {x : PadicAlgCl p.val} {gain : ℝ}
    (short : Bool) {m : ℝ} (t d j : ℝ)
    (h : JBound (x - ε short) m (m - 1))
    (hm : s.vd p.val < m - s.wild p.val)
    (ht : 0 ≤ t) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : t ≤ s.depth p.val short m)
    (hd : t*d ≤ s.depth p.val short m - 1)
    (hj : j ≤ score q (s.weightLog short) 1 d)
    (hg : gain ≤ 2 * s.vf p.val short + t * j) :
    Local s p q x gain := by
  apply Local.active short t (t*d) h hm hc hd (by positivity) (mul_le_of_le_one_right ht hd1)
  rw [score_scale_one _ _ _ ht]
  exact hg.trans (by gcongr)

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Valuation
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real

variable {p : ℕ} {a b c : ℝ}

variable {K : Type*} [NormedField K] {x y : K}

theorem VBound.zero : VBound p (0 : K) a := by
  rw [VBound, norm_zero]
  positivity

theorem VExact.one : VExact p (1 : K) 0 := by simp [VExact]

theorem VBound.of_norm_le (hx : VBound p x a) (h : ‖y‖ ≤ ‖x‖) : VBound p y a :=
  h.trans hx

theorem VExact.bound (hx : VExact p x a) : VBound p x a := le_of_eq hx

theorem VBound.neg (hx : VBound p x a) : VBound p (-x) a := by
  rwa [VBound, norm_neg]

theorem VExact.neg (hx : VExact p x a) : VExact p (-x) a := by
  rwa [VExact, norm_neg]

theorem VBound.add [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x + y) a :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem VBound.sub [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable [hp : Fact p.Prime]

private theorem p_one : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

private theorem p_pos : 0 < (p : ℝ) := zero_lt_one.trans p_one

theorem VBound.mono (hx : VBound p x a) (h : b ≤ a) : VBound p x b :=
  le_trans hx ((Real.rpow_le_rpow_left_iff p_one).2 (neg_le_neg h))

theorem VBound.add_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x + y) (min a b) :=
  (hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))

theorem VExact.bound_iff (hx : VExact p x a) : VBound p x b ↔ b ≤ a := by
  rw [VBound, hx, Real.rpow_le_rpow_left_iff p_one, neg_le_neg_iff]

theorem VExact.unique (hx : VExact p x a) (hx' : VExact p x b) : a = b :=
  le_antisymm (hx'.bound_iff.mp hx.bound) (hx.bound_iff.mp hx'.bound)

theorem VExact.norm_lt (hx : VExact p x a) (hy : VBound p y b) (h : a < b) :
    ‖y‖ < ‖x‖ := by
  rw [hx]
  exact lt_of_le_of_lt hy ((Real.rpow_lt_rpow_left_iff p_one).mpr (neg_lt_neg h))

theorem VExact.add_of_lt [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VBound p y b) (h : a < b) : VExact p (x + y) a := by
  have hlt := hx.norm_lt hy h
  rw [VExact, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le, hx]

theorem VExact.add_of_ne [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VExact p y b) (h : a ≠ b) :
    VExact p (x + y) (min a b) := by
  rcases h.lt_or_gt with h|h
  · rw [min_eq_left h.le]
    exact hx.add_of_lt hy.bound h
  · rw [add_comm, min_eq_right h.le]
    exact hy.add_of_lt hx.bound h

theorem VExact.sub_of_ne [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VExact p y b) (h : a ≠ b) :
    VExact p (x - y) (min a b) := by
  rw [sub_eq_add_neg]
  exact hx.add_of_ne hy.neg h

theorem VExact.ne (hx : VExact p x a) : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos p_pos _

theorem VBound.mul (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (x * y) (a + b) := by
  rw [VBound, norm_mul, neg_add, Real.rpow_add p_pos]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

theorem VExact.mul (hx : VExact p x a) (hy : VExact p y b) :
    VExact p (x * y) (a + b) := by
  rw [VExact, norm_mul, neg_add, Real.rpow_add p_pos, hx, hy]

theorem VExact.inv (hx : VExact p x a) : VExact p x⁻¹ (-a) := by
  rw [VExact, norm_inv, hx, ← Real.rpow_neg p_pos.le]

theorem VBound.div (hx : VBound p x a) (hy : VExact p y b) :
    VBound p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound

theorem VExact.div (hx : VExact p x a) (hy : VExact p y b) :
    VExact p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

theorem VExact.cancel_left (hx : VExact p x a) (h : VBound p (x * y) (a + b)) :
    VBound p y b := by
  simpa only [mul_div_cancel_left₀ _ hx.ne, add_sub_cancel_left] using h.div hx

theorem VExact.pow (hx : VExact p x a) (n : ℕ) : VExact p (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact VExact.one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem VExact.of_log (hx : x ≠ 0) : VExact p x (-log ‖x‖ / log p) := by
  rw [VExact, Real.rpow_def_of_pos p_pos, neg_div, neg_neg, mul_div_cancel₀ _
    (Real.log_pos p_one).ne', Real.exp_log (norm_pos_iff.mpr hx)]

theorem VExact.exists (hx : x ≠ 0) : ∃ a, VExact p x a :=
  ⟨_, VExact.of_log hx⟩

theorem VExact.of_pow {n : ℕ} (hx : VExact p (x^n) a) (hn : n ≠ 0) :
    VExact p x (a/n) := by
  obtain ⟨b,hb⟩ := VExact.exists (p:=p) (x:=x)
    (fun h => hx.ne (by rw [h, zero_pow hn]))
  rw [hx.unique (hb.pow n), mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
  exact hb

theorem VBound.coe {x : PadicAlgCl p} (h : VBound p x a) :
    VBound p (x : ℂ_[p]) a := by simpa [VBound] using h

theorem VExact.coe {x : PadicAlgCl p} (h : VExact p x a) :
    VExact p (x : ℂ_[p]) a := by simpa [VExact] using h

theorem VExact.padic {x : ℚ_[p]} (hx : x ≠ 0) :
    VExact p (algebraMap ℚ_[p] (PadicAlgCl p) x) x.valuation := by
  rw [VExact, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hx,
    ← Int.cast_neg, Real.rpow_intCast]

theorem VExact.natCast {n : ℕ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (padicValNat p n) := by
  simpa only [map_natCast, Padic.valuation_natCast, Int.cast_natCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)

theorem VExact.self : VExact p (p : PadicAlgCl p) 1 := by
  simpa only [padicValNat.self hp.out.one_lt, Nat.cast_one] using
    VExact.natCast (p:=p) hp.out.ne_zero

theorem VExact.prime {q : ℕ} (hq : Nat.Prime q) :
    VExact p (q : PadicAlgCl p) (if p = q then 1 else 0) := by
  split
  next h => subst q; exact VExact.self
  next h =>
    have hv : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd
      ((Nat.prime_dvd_prime_iff_eq hp.out hq).not.mpr h)
    simpa only [hv, Nat.cast_zero] using VExact.natCast (p:=p) hq.ne_zero

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b c d e f : ℝ}

/-! ## Fixed jet, linear proxy for the derivative -/

theorem VBound.congr {K : Type*} [Norm K] {x y : K} {p : ℕ}
    (hx : VBound p x a) (h : y = x) : VBound p y a := h.symm ▸ hx

namespace Jet

theorem D_zero (j : Jet p) : j.D 0 = 0 := by
  simpa using j.add 0 0

theorem D_one (j : Jet p) : VBound p (j.D 1) 0 := by
  simpa [VBound, PadicComplex.coe_eq] using j.mul 1 1

theorem add_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y a) :
    VBound p (j.D (x + y) - j.D x - j.D y) a :=
  (j.add x y).trans (max_le hx hy)

theorem mul_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (j.D (x * y) - x * j.D y - y * j.D x) (a + b) := by
  have h := j.mul x y
  rw [← norm_mul] at h
  exact h.trans (hx.mul hy)

theorem proxy (j : Jet p) (hx : VBound p x a) : j.Proxy x (j.D x) a :=
  ⟨hx, by rw [sub_self]; exact VBound.zero⟩

namespace Proxy

variable {j : Jet p} {dx dy : ℂ_[p]}

theorem mono (hx : j.Proxy x dx a) (h : b ≤ a) : j.Proxy x dx b :=
  ⟨hx.val.mono h, hx.err.mono h⟩

theorem zero : j.Proxy 0 0 a :=
  ⟨VBound.zero, by rw [D_zero, sub_zero]; exact VBound.zero⟩

theorem one : j.Proxy 1 0 0 :=
  ⟨VExact.one.bound, by rw [sub_zero]; exact j.D_one⟩

theorem add (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) :
    j.Proxy (x+y) (dx+dy) a := by
  refine ⟨hx.val.add hy.val, ?_⟩
  apply (((j.add_err hx.val hy.val).add hx.err).add hy.err).congr
  ring

theorem neg (hx : j.Proxy x dx a) : j.Proxy (-x) (-dx) a := by
  refine ⟨hx.val.neg, ?_⟩
  have h := j.add_err hx.val.neg hx.val
  rw [neg_add_cancel, D_zero] at h
  apply ((h.add hx.err).neg).congr
  ring

theorem mul (hx : j.Proxy x dx a) (hy : j.Proxy y dy b) :
    j.Proxy (x*y) (x*dy+y*dx) (a+b) := by
  refine ⟨hx.val.mul hy.val, ?_⟩
  apply (((j.mul_err hx.val hy.val).add (hx.val.coe.mul hy.err)).add
    (hx.err.mul hy.val.coe)).congr
  ring

theorem der_iff (hx : j.Proxy x dx a) (h : b ≤ a) :
    VBound p (j.D x) b ↔ VBound p dx b := by
  constructor
  · intro hD
    simpa using hD.sub (hx.err.mono h)
  · intro hd
    simpa using (hx.err.mono h).add hd

theorem pow (hx : j.Proxy x dx a) (n : ℕ) :
    j.Proxy (x^n) (n * (x : ℂ_[p])^(n-1) * dx) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, zero_mul]; exact one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, Nat.cast_succ, add_mul _ _ a, one_mul a, Nat.add_sub_cancel]
    convert ih.mul hx using 1
    all_goals try with_reducible_and_instances rfl
    simp only [PadicComplex.coe_eq, map_pow]
    cases n with
    | zero => simp
    | succ n => rw [pow_succ, Nat.succ_sub_one]; ring

theorem inv (hx : j.Proxy x dx a) (he : VExact p x a) :
    j.Proxy x⁻¹ (-(x : ℂ_[p])⁻¹^2 * dx) (-a) := by
  have hv := he.inv.bound
  refine ⟨hv, ?_⟩
  have h := hx.mul (j.proxy hv)
  rw [mul_inv_cancel₀ he.ne, add_neg_cancel] at h
  apply he.coe.cancel_left
  rw [add_neg_cancel]
  apply ((h.der_iff le_rfl).mp j.D_one).congr
  simp only [PadicComplex.coe_eq, map_inv₀]
  have hne := he.coe.ne
  rw [PadicComplex.coe_eq] at hne
  field_simp
  ring

end Proxy

end Jet

/-! ## Rules for uniform bounds -/

theorem JExact.bound (hx : JExact x a d) : JBound x a d :=
  ⟨hx.val.bound, hx.der⟩

theorem JBound.exact (hx : JBound x a d) (h : VExact p x b) : JExact x b d :=
  ⟨h, hx.der⟩

theorem JBound.mono (hx : JBound x a d) (h : b ≤ a) (h' : e ≤ d) : JBound x b e :=
  ⟨hx.val.mono h, fun j => (hx.der j).mono h'⟩

theorem JExact.mono (hx : JExact x a d) (h : e ≤ d) : JExact x a e :=
  ⟨hx.val, fun j => (hx.der j).mono h⟩

theorem JBound.der_val (hx : JBound x a d) : VBound p x d := by
  let j : Jet p := {
    D := fun x => (x : ℂ_[p])
    add := by
      intro x y
      simp only [PadicComplex.coe_eq, map_add, add_sub_cancel_left, sub_self, norm_zero]
      positivity
    mul := by
      intro x y
      simp only [PadicComplex.coe_eq, map_mul, sub_self, zero_sub, norm_neg, norm_mul,
        norm_algebraMap']
      exact (mul_comm ..).le
  }
  simpa [VBound, j] using hx.der j

theorem JExact.le (hx : JExact x a d) : d ≤ a :=
  hx.val.bound_iff.mp hx.bound.der_val

theorem JBound.zero : JBound (0 : PadicAlgCl p) a d :=
  ⟨VBound.zero, fun j => by rw [j.D_zero]; exact VBound.zero⟩

theorem JExact.one : JExact (1 : PadicAlgCl p) 0 0 :=
  ⟨VExact.one, Jet.D_one⟩

theorem JBound.add (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x+y) a d := by
  refine ⟨hx.val.add hy.val, fun j => ?_⟩
  have h := (j.proxy hx.der_val).add (j.proxy hy.der_val)
  exact (h.der_iff le_rfl).mpr ((hx.der j).add (hy.der j))

theorem JBound.neg (hx : JBound x a d) : JBound (-x) a d :=
  ⟨hx.val.neg, fun j =>
    ((j.proxy hx.der_val).neg.der_iff le_rfl).mpr (hx.der j).neg⟩

theorem JExact.neg (hx : JExact x a d) : JExact (-x) a d :=
  hx.bound.neg.exact hx.val.neg

theorem JBound.mul (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x*y) (a+b) (min (a+e) (b+d)) := by
  refine ⟨hx.val.mul hy.val, fun j => ?_⟩
  have h := (j.proxy hx.val).mul (j.proxy hy.der_val)
  exact (h.der_iff (min_le_left ..)).mpr
    ((hx.val.coe.mul (hy.der j)).add_min (hy.val.coe.mul (hx.der j)))

theorem JExact.mul (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x*y) (a+b) (min (a+e) (b+d)) :=
  (hx.bound.mul hy.bound).exact (hx.val.mul hy.val)

theorem JExact.inv (hx : JExact x a d) : JExact x⁻¹ (-a) (d - 2*a) := by
  refine ⟨hx.val.inv, fun j => ?_⟩
  rw [((j.proxy hx.val.bound).inv hx.val).der_iff (by linarith [hx.le])]
  exact (((hx.val.coe.inv.pow 2).neg.bound).mul (hx.der j)).mono (by push_cast <;> linarith)

theorem JBound.div (hx : JBound x a d) (hy : JExact y b e) :
    JBound (x/y) (a-b) (min (a+(e-2*b)) (-b+d)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound

theorem JBound.mul_loss (hx : JBound x a (a-d)) (hy : JBound y b (b-d)) :
    JBound (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono le_rfl (le_min (by linarith) (by linarith))

theorem JBound.div_loss (hx : JBound x a (a-d)) (hy : JExact y b (b-d)) :
    JBound (x/y) (a-b) (a-b-d) :=
  (hx.div hy).mono le_rfl (le_min (by linarith) (by linarith))

theorem JExact.div (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x/y) (a-b) (min (a+(e-2*b)) (-b+d)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

theorem JExact.mul_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono (le_min (by linarith) (by linarith))

theorem JExact.div_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x/y) (a-b) (a-b-d) :=
  (hx.div hy).mono (le_min (by linarith) (by linarith))

theorem JExact.pow_loss (hx : JExact x a (a-d)) (n : ℕ) :
    JExact (x^n) (n*a) (n*a-d) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one.mono (by linarith [hx.le])
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul_loss hx

theorem JExact.of_pow {n : ℕ} (hx : JExact (x^n) a (a-d))
    (hn : VExact p (n : PadicAlgCl p) b) : JExact x (a/n) (a/n-d-b) := by
  have hn0 : n ≠ 0 := by exact_mod_cast hn.ne
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have he := hx.val.of_pow hn0
  refine ⟨he, fun j => ?_⟩
  have hf := hn.coe.mul (he.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast] at hf
  apply hf.cancel_left
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, mul_div_cancel₀ _ hnR]
  have hproxy := (j.proxy he.bound).pow n
  rw [mul_div_cancel₀ _ hnR] at hproxy
  exact ((hproxy.der_iff hx.le).mp (hx.der j)).mono (by linarith)

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Cast
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime]

theorem JBound.natCast (n : ℕ) : JBound (n : PadicAlgCl p) 0 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.add JExact.one.bound

theorem JBound.intCast (n : ℤ) : JBound (n : PadicAlgCl p) 0 0 := by
  cases n with
  | ofNat n => simpa using (natCast (p:=p) n)
  | negSucc n => simpa using (natCast (p:=p) (n+1)).neg

theorem JExact.self : JExact (p : PadicAlgCl p) 1 (1-1) := by
  rw [sub_self]
  exact (JBound.natCast p).exact VExact.self

theorem JExact.natCast {n : ℕ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValNat p n) (padicValNat p n - 1 : ℝ) := by
  refine ⟨VExact.natCast hn, ?_⟩
  generalize hm : padicValNat p n = m
  obtain ⟨k,hk⟩ : p^m ∣ n := hm ▸ pow_padicValNat_dvd
  rw [hk, Nat.cast_mul, Nat.cast_pow]
  have h := (self (p:=p)).pow_loss m
  have h' := h.bound.mul_loss ((JBound.natCast k).mono le_rfl (by norm_num))
  rw [mul_one, add_zero] at h'
  exact h'.der

theorem JExact.intCast {n : ℤ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValInt p n) (padicValInt p n - 1 : ℝ) := by
  cases n with
  | ofNat n =>
    simpa [padicValInt] using (natCast (p:=p) (n:=n) (by simpa using hn))
  | negSucc n =>
    simpa [padicValInt] using (natCast (p:=p) (n:=n+1) (by omega)).neg

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Peel
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {h m w : ℝ}

/-- Keep full precision by not subtracting 1 after powering but using the
known proximity to 1 at the input. -/
theorem Jet.Proxy.pow_sub_one {j : Jet p} {dx : ℂ_[p]}
    (hx : j.Proxy (x - 1) dx h) (hh : 0 ≤ h) (n : ℕ) :
    j.Proxy (x^n - 1) (n * (x : ℂ_[p])^(n-1) * dx) h := by
  have hx' : j.Proxy x dx 0 := by simpa using (hx.mono hh).add one
  induction n with
  | zero => simpa using (zero (j:=j) (a:=h))
  | succ n ih =>
    have h₁ := ih.mul hx'
    rw [add_zero] at h₁
    convert h₁.add hx using 1
    · ring
    · simp only [PadicComplex.coe_eq, map_sub, map_pow, map_one, Nat.cast_succ, Nat.succ_sub_one]
      cases n with
      | zero => simp
      | succ n => rw [pow_succ, Nat.succ_sub_one]; ring

theorem JBound.peel_one {n : ℕ} (hx : JBound (x^n - 1) m (m-1))
    (hn : VExact p (n : PadicAlgCl p) w) (hw : w ≤ 1)
    (hnear : VBound p (x-1) (m-w)) (hm : w < m) :
    JBound (x-1) (m-w) (m-w-1) := by
  have hunit : VExact p x 0 := by
    simpa using VExact.one.add_of_lt hnear (sub_pos.mpr hm)
  refine ⟨hnear, fun j => ?_⟩
  have hproxy := (j.proxy hnear).pow_sub_one (sub_nonneg.mpr hm.le) n
  have hcoeff := hn.coe.mul (hunit.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast, mul_zero, add_zero] at hcoeff
  apply hcoeff.cancel_left
  rw [show w + (m-w-1) = m-1 by ring]
  exact (hproxy.der_iff (by linarith)).mp (hx.der j)

theorem JBound.peel {n : ℕ} (hx : JBound (x^n - y^n) m (m-1))
    (hy : JExact y 0 (0-1))
    (hn : VExact p (n : PadicAlgCl p) w) (hw : w ≤ 1)
    (hnear : VBound p (x-y) (m-w)) (hm : w < m) :
    JBound (x-y) (m-w) (m-w-1) := by
  have hne := hy.val.ne
  have hz := hx.div_loss (hy.pow_loss n)
  rw [sub_div, div_self (pow_ne_zero n hne), ← div_pow, mul_zero, sub_zero] at hz
  have hnear' := hnear.div hy.val
  rw [sub_div, div_self hne, sub_zero] at hnear'
  have h := (hz.peel_one hn hw hnear' hm).mul_loss hy.bound
  rwa [sub_mul, div_mul_cancel₀ _ hne, one_mul, add_zero] at h

theorem VExact.two : VExact p (2 : PadicAlgCl p) (if p = 2 then 1 else 0) := by
  simpa only [Nat.cast_ofNat] using VExact.prime (p:=p) Nat.prime_two

theorem VExact.two_le (h : VExact p (2 : PadicAlgCl p) w) : w ≤ 1 := by
  rw [h.unique two]
  split <;> norm_num

theorem JExact.two_of (h : VExact p (2 : PadicAlgCl p) w) :
    JExact (2 : PadicAlgCl p) w (w-1) := by
  have hb := JBound.natCast (p:=p) 2
  rw [Nat.cast_ofNat] at hb
  exact (hb.exact h).mono (sub_nonpos.mpr h.two_le)

private theorem peel_sq_aux (hx : JExact (x^2 - y^2) m (m-1))
    (hy : JExact y 0 (0-1)) (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w)
    (hl : ‖x-y‖ ≤ ‖x+y‖) :
    JExact (x-y) (m-w) (m-w-1) ∧ JExact (x+y) w (w-1) := by
  have he : JExact (2*y) w (w-1) := by
    simpa only [add_zero] using (JExact.two_of ht).mul_loss hy
  have eq : x+y - (x-y) = 2*y := by ring
  have hle : ‖2*y‖ ≤ ‖x+y‖ := by
    rw [← eq, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg, max_eq_left hl]
  have near : VBound p (x-y) (m-w) := by
    apply he.val.cancel_left
    rw [add_sub_cancel]
    apply hx.val.bound.of_norm_le
    rw [sq_sub_sq, norm_mul, norm_mul (x+y)]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have h₁ := hx.bound.peel hy (by simpa using ht) ht.two_le near hm
  have h₂ : JBound (x+y) w (w-1) := by
    rw [← sub_add_cancel (x+y) (x-y), eq]
    exact he.bound.add (h₁.mono hm' (by linarith))
  have h₂v : VExact p (x+y) w := le_antisymm h₂.val (by rwa [← he.val])
  have h₁v := hx.val.div h₂v
  rw [sq_sub_sq, mul_div_cancel_left₀ _ h₂v.ne] at h₁v
  exact ⟨h₁.exact h₁v, h₂.exact h₂v⟩

theorem JExact.peel_sq (hx : JExact (x^2 - y^2) m (m-1))
    (hy : JExact y 0 (0-1)) (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w) :
    (JExact (x-y) (m-w) (m-w-1) ∧ JExact (x+y) w (w-1)) ∨
    (JExact (x+y) (m-w) (m-w-1) ∧ JExact (x-y) w (w-1)) := by
  rcases le_total ‖x-y‖ ‖x+y‖ with h|h
  · exact Or.inl (peel_sq_aux hx hy ht hm hm' h)
  · right
    rw [← sub_neg_eq_add, sub_eq_add_neg x y]
    exact peel_sq_aux (by rwa [neg_sq]) hy.neg ht hm hm'
      (by rwa [sub_neg_eq_add, ← sub_eq_add_neg])

theorem JExact.peel_sq_one (hx : JExact (x^2 - 1) m (m-1))
    (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w) :
    (JExact (x-1) (m-w) (m-w-1) ∧ JExact (x+1) w (w-1)) ∨
    (JExact (x+1) (m-w) (m-w-1) ∧ JExact (x-1) w (w-1)) :=
  peel_sq (by rwa [one_pow]) (one.mono (by norm_num)) ht hm hm'

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_FiberLocal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Shape

namespace Fiber

-- q852 port: named copy of Lean's auxiliary `q._proof_4` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `q._proof_3` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `q._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `q._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

lemma k_pos (F : Fiber) : 0 < F.k := by unfold k; split <;> decide

lemma d_pos (F : Fiber) : 0 < F.d := by cases F <;> simp [d, s, k, n]

lemma one_lt_q (F : Fiber) : 1 < F.q := by cases F <;> norm_num [q]

-- q852 port: named copy of Lean's auxiliary `minM._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.minM.q852aux_2 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `cap._proof_3` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_3 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `cap._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_2 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `cap._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

lemma mate_pow {K : Type*} [Ring K] (F : Fiber) (a : K) :
    (F.mate a) ^ F.k = a ^ F.k := by
  unfold mate k
  split <;> simp

section
variable {p : ℕ} [Fact p.Prime]

variable {F : Fiber} {M j : ℝ} {X Y : PadicAlgCl p} {x g : ℝ}

lemma Pays.mono {c₁ c₂ : ℝ} (h : F.Pays X x c₁) (le : c₁ ≤ c₂) : F.Pays X x c₂ :=
  ⟨h.nonneg, h.one, h.rebate.mono (by gcongr)⟩

lemma Input.padMin (h : F.Input M j X Y g) {a b : PadicAlgCl p}
    (ha : a ^ F.k = X) (hb : b ^ F.k = Y) :
    F.s.padMin a b = 0 := by
  subst X Y
  obtain ⟨hx,hy,cop,-,-,-,-⟩ := h
  have vx := hx.one.val.of_pow F.k_pos.ne'
  have vy := hy.one.val.of_pow F.k_pos.ne'
  rw [Shape.padMin, vx.padVal, vy.padVal, min_div_div_right (Nat.cast_nonneg _)]
  rw [cop, zero_div, mul_zero]

end

private lemma safe (F : Fiber) (p : ℕ) : Safe F p := by
  rw [safe_iff]
  cases F <;>
    simp [u, offset, loss, s, same, minM, cap, vf, vd, wild, n]
  all_goals split_ifs <;> first | omega | norm_num

variable {F : Fiber} {p : Nat.Primes} {M j : ℝ}
  {X Y r : PadicAlgCl p.val} {x y tax t : ℝ}

private lemma inactive (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
    (nn : 0 ≤ tax) (hr : r ^ F.k = X / Y) :
    F.s.Local p F.q r (-tax - F.loss p.val) := by
  have S := F.safe p.val
  have hk : VExact p.val (F.k : PadicAlgCl p.val) (F.u p.val) := by
    unfold k u
    split
    · rw [Nat.cast_one]; exact .one
    · rw [Nat.cast_ofNat]; exact .two
  have vx := hx.nonneg
  have vy := hy.nonneg
  have vd := F.d_pos
  have hp : JExact (r ^ F.k) (x-y) (x-y - (tax + (x+y)/F.d)) := by
    rw [hr]
    exact JExact.div_loss (hx.rebate.mono (by gcongr; linarith))
      (hy.rebate.mono (by gcongr; linarith))
  have h := hp.of_pow hk
  rw [sub_sub _ (tax + _) _] at h
  have vu := S.u_nonneg
  refine .inactive h (by positivity) (le_min ?_ ?_)
  · linarith only [nn, S.base]
  · have abs_eq : |x - y| = x + y := by
      rcases le_total x y with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith only [cop, min_eq_left h]
      · rw [abs_of_nonneg (by linarith)]
        linarith only [cop, min_eq_right h]
    rw [abs_div, abs_eq, abs_of_nonneg (Nat.cast_nonneg _), div_div, d]
    linarith only [S.cost]

lemma Valid.min_three (h : F.Valid M j) : 3 ≤ M :=
  le_trans (by unfold minM; split <;> norm_num) h.lower

/-- Scale the pair of unit score-tests by z=t−offset/(1−1/M),
so even in the wild branches both tests fit their depth budgets. -/
private lemma active_scale (h : F.Valid M j) (ht : M ≤ t) (p : Nat.Primes) :
    ∃ g : Bool → ℝ,
      (∀ (b : Bool) (r : PadicAlgCl p.val),
        JExact (r - ε b) (t - F.u p.val) (t - F.u p.val - 1) →
        F.s.Local p F.q r (g b)) ∧
      2 * (j*t - F.loss p.val) ≤ g true + g F.same := by
  have S := F.safe p.val
  let D := (M-1)/M
  let O := F.offset p.val
  let z := t - O/D
  have hm := h.min_three
  have pm : 0 < M := by linarith only [hm]
  have pd : 0 < D := div_pos (by linarith only [hm]) pm
  have leD : D ≤ 1 := (div_le_one pm).mpr (by linarith)
  have md : M * D = M - 1 := mul_div_cancel₀ _ pm.ne'
  have off : O ≤ M-1 := S.off1.trans (by gcongr; exact h.lower)
  have pz : 0 ≤ z := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ pd]
    exact off.trans (by rw [← md]; gcongr)
  have od : O / D * D = O := div_mul_cancel₀ _ pd.ne'
  refine ⟨fun b => 2*F.s.vf p.val b + z*F.unitGain M b, ?_, ?_⟩
  · intro b r hr
    have dep : t - O ≤ F.s.depth p.val b (t - F.u p.val) := by
      unfold O offset depth
      linarith only [S.vf b]
    refine Local.scaled b z D (F.unitGain M b) hr.bound ?_ pz pd.le leD ?_ ?_ le_rfl le_rfl
    · unfold O offset at off
      linarith only [off,ht]
    · exact le_trans (sub_le_sub_left (le_div_self S.off0 pd leD) t) dep
    · unfold z
      linarith only [dep, od, md,
        mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr leD)]
  · have e : O/D*j ≤ F.cap * O := calc
      _ ≤ O/D * (F.cap * D) :=
        mul_le_mul_of_nonneg_left h.capped (div_nonneg S.off0 pd.le)
      _ = _ := by rw [mul_left_comm, od]
    have e' := e.trans S.compensate
    have tame := mul_le_mul_of_nonneg_left h.tame pz
    unfold z at *
    linarith only [tame,e']

/-- Mean local gain on the two roots. -/
lemma Input.gain (h : F.Valid M j) {g : ℝ} (inp : F.Input M j X Y g)
    (hr : r ^ F.k = X / Y) :
    ∃ a b, F.s.Local p F.q r a ∧ F.s.Local p F.q (F.mate r) b ∧
      2 * (g - F.loss p.val) ≤ a + b := by
  obtain @⟨t,x,y,tax,hx,hy,cop,ht,hm,nn,le⟩ := inp
  rcases hm with h0 | hm
  · refine ⟨_, _, inactive hx hy cop nn hr,
      inactive hx hy cop nn ((F.mate_pow r).trans hr), ?_⟩
    rw [h0] at le
    linarith only [le]
  have ht3 := h.min_three.trans hm
  -- X and Y are units here.
  have vy : y = 0 := by
    by_cases eq : x = y
    · rwa [eq, min_self] at cop
    · have e := hx.one.val.sub_of_ne hy.one.val eq
      rw [cop] at e
      linarith only [ht3, ht.val.unique e]
  have close : JExact (r ^ F.k - 1) t (t - 1) := by
    have c := ht.div_loss hy.one
    rw [sub_div, div_self hy.one.val.ne, vy, sub_zero] at c
    rwa [hr]
  obtain ⟨G, good, total⟩ := active_scale h hm p
  have enough : 2 * (g - F.loss p.val) ≤ G true + G F.same :=
    (show _ ≤ 2 * (j*t - F.loss p.val) from by linarith only [le, nn]).trans total
  unfold k at close
  unfold u at good
  unfold same at enough
  unfold mate
  by_cases eq : F = three
  · simp only [ite_eq_left eq, pow_one] at close
    simp only [ite_eq_left eq, sub_zero] at good
    rw [decide_eq_true eq] at enough
    rw [ite_eq_left eq]
    exact ⟨_, _, good true r close, good true r close, enough⟩
  · rw [ite_eq_right eq] at close good ⊢
    rw [decide_eq_false eq] at enough
    let v := VExact.two (p := p.val)
    rcases close.peel_sq_one v (by linarith only [ht3,v.two_le])
        (by linarith only [ht3,v.two_le]) with ⟨e,_⟩|⟨e,_⟩
    · exact ⟨_, _, good true r e,
        good false (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), enough⟩
    · rw [add_comm (G true)] at enough
      exact ⟨_, _, good false r (by simpa [ε] using e),
        good true (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), enough⟩

end Fiber

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Shape
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Basic identities for square and hexagon roots.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

variable (s : Shape) {K L : Type*} [Field K] [Field L]

lemma n_prime : s.n.Prime := by cases s <;> unfold n <;> decide

lemma n_pos : 0 < s.n := s.n_prime.pos

lemma exists_root (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ w : K, s.Root w := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((s.e:K)^2 - 4) (show 0 < 2 by decide)
  exact ⟨(d - s.e)/2, by unfold Root; linear_combination hd / 4⟩

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_FiberGlobal
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber

open Real

variable {F : Fiber} {M j : ℝ}

-- q852 port: named copy of Lean's auxiliary `totalLoss._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `totalLoss._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

private lemma sum_loss (F : Fiber) :
    HasPrimeSum (fun p => F.loss p.val) F.totalLoss := by
  cases F
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.three.div_const 2
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.two
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
      (HasPrimeSum.three.div_const 2).add HasPrimeSum.two

variable {ι : Type}

variable {X Y : ι → Qbar}

private lemma OK.inv {r : Qbar} (h : OK r) : OK r⁻¹ := by
  simp [OK, inv_eq_iff_eq_inv] at *
  exact h

private lemma Family.avoids (fam : F.Family X Y) (i : ι)
    {r : Qbar} (h : r ^ F.k = X i / Y i) : OK r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by rwa [zero_pow F.k_pos.ne', zero_mul] at eq)
  · exact fam.xy i (by simpa using eq)
  · unfold k at eq
    split at eq
    · exact fam.opp ‹_› i (by simpa using eq)
    · exact fam.xy i (by simpa using eq)

private lemma envelope [Fintype ι] (fam : F.Family X Y) (w : Qbar) :
    ∃ R : Finset Qbar,
      (∀ i r, r ^ F.k = X i / Y i → r ∈ R) ∧
      R.card ≤ 2 * (Fintype.card ι * F.k) ∧
      (∀ r ∈ R, OK r) ∧ inverseStable w R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset F.k (X i / Y i)
  have card : S.card ≤ Fintype.card ι * F.k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ S ↔ ∃ i, r ^ F.k = X i / Y i := by
    simp [S, Polynomial.mem_nthRootsFinset F.k_pos]
  have ok (r : Qbar) (hr : r ∈ S) : OK r := by
    obtain ⟨i,eq⟩ := (mem r).mp hr
    exact fam.avoids i eq
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · exact fun i r h => Finset.mem_union_left _ ((mem r).mpr ⟨i,h⟩)
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add card (Finset.card_image_le.trans card))
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h|⟨r,h,rfl⟩
    · exact ok r h
    · exact (ok r h).inv
  · intro r hr σ
    have map (z : Qbar) (hz : z ∈ S) : σ z ∈ S := by
      obtain ⟨i,eq⟩ := (mem z).mp hz
      rw [mem, ← map_pow, eq]
      exact fam.map σ i
    simp only [Finset.mem_union, Finset.mem_image] at hr ⊢
    rcases hr with h|⟨r,h,rfl⟩
    · exact ⟨fun _ => .inl (map _ h), fun _ => .inr ⟨_, map _ h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨_, map _ h, rfl⟩, fun _ => .inl (map _ h)⟩

private lemma arch_pow (F : Fiber) (z : ℂ) :
    ‖z‖ ^ ((2:ℝ)/F.s.n) = ‖z ^ F.k‖ ^ (2 / F.d) := by
  have kn : (F.k : ℝ) ≠ 0 := by exact_mod_cast F.k_pos.ne'
  rw [norm_pow, ← rpow_natCast_mul (norm_nonneg _), d, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ kn]

private lemma roots (F : Fiber) (X Y : Qbar) : Nonempty (Roots F X Y) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq X F.k_pos
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq Y F.k_pos
  refine ⟨⟨fun i => bif i then a else F.mate a, fun _ => b, ?_, fun _ => hb, ?_⟩⟩
  · rintro (_|_) <;> simp [mate_pow, ha]
  · unfold mate; split <;> simp [neg_div]

private lemma localPair (h : F.Valid M j) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : Roots F X Y) {g : ℝ}
    (inp : F.Input M j (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, F.s.Local p F.q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        F.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - F.loss p.val) ≤ ∑ i, f i := by
  have xa i : (σ (rt.a i))^F.k = σ X := by rw [← map_pow, rt.ha]
  have xb i : (σ (rt.b i))^F.k = σ Y := by rw [← map_pow, rt.hb]
  obtain ⟨a,b,ha,hb,ge⟩ :=
    inp.gain h (show (σ (rt.a true) / σ (rt.b true))^F.k = σ X / σ Y
      from by rw [div_pow, xa, xb])
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, inp.padMin (xa i) (xb i)⟩, ?_⟩
  · cases i
    · have mapMate (z : Qbar) : σ (F.mate z) = F.mate (σ z) := by
        unfold mate
        split <;> simp
      rw [← map_div₀, rt.mate, mapMate, map_div₀]
      exact hb
    · exact ha
  · rw [Fintype.sum_bool]
    exact ge

/-- Bound a sum of input gains across all primes. -/
theorem bound [Fintype ι] [Nonempty ι]
    (global : Global Shape.Local) (h : F.Valid M j) (fam : F.Family X Y)
    {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, F.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, F.Input M j (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card ι * g p ≤ ∑ i, u i) :
    G ≤ A + F.expense (Fintype.card ι) := by
  let t (i : ι) := (roots F (X i) (Y i)).some
  let a (i : ι × Bool) := (t i.1).a i.2
  let b (i : ι × Bool) := (t i.1).b i.2
  obtain ⟨w,hw⟩ := F.s.exists_root Qbar
  obtain ⟨R,mem,card,avoid,stable⟩ := envelope fam w
  have ab (i : ι × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, Roots.ha, Roots.hb]
  have net := sum.sub F.sum_loss
  rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine (global F.s w R a b F.q A _ _ hw stable avoid ab F.one_lt_q
    net.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [arch_pow, arch_pow, ← map_pow, ← map_pow, Roots.ha, Roots.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i => localPair h p σ (t i) (inp i)
    refine ⟨fun i => f i.1 i.2,
      fun i => ⟨(loc _ _).1, (loc _ _).2.le⟩, ?_⟩
    have e (i : ι × Bool) : F.s.padMin (σ (a i)) (σ (b i)) = 0 := (loc _ _).2
    simp only [e, add_zero, Fintype.card_prod, Fintype.card_bool]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    linarith only [ge]
  · have n_pos := F.s.n_pos
    have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
    gcongr
    rw [d, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have le : (R.card : ℝ) ≤ 2 * (Fintype.card ι * F.k : ℝ) := by exact_mod_cast card
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg F.s.n)]

end OAI.NumberTheory.Beal.Cyclic.Fiber
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Numerics_Raw
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Raw fractions for the `beal_num` tactic.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

namespace Q

theorem den_pos (a : Q) : 0 < a.den :=
  Nat.succ_le_iff.mp (le_max_right ..)

theorem pos (a : Q) : 0 < (a.den : ℝ) := by exact_mod_cast a.den_pos

theorem val_mk (n : Int) (d : Nat) (h : 0 < d) :
    val ⟨n, d⟩ = n / (d : ℝ) := by
  simp [val, den, Nat.max_eq_left (show 1 ≤ d from h)]

variable (a b : Q)

@[simp] theorem ble_spec : a.ble b = true ↔ a.val ≤ b.val := by
  rw [val, val, div_le_div_iff₀ a.pos b.pos, ble, decide_eq_true_eq]
  norm_cast

@[simp] theorem val_min : (a.min b).val = Min.min a.val b.val := by
  simp only [min, ble_spec]; split <;> simp <;> linarith

@[simp] theorem val_max : (a.max b).val = Max.max a.val b.val := by
  simp only [max, ble_spec]; split <;> simp <;> linarith

@[simp] theorem val_neg : a.neg.val = -a.val := by
  rw [neg, val_mk _ _ a.den_pos, val, Int.cast_neg, neg_div]

@[simp] theorem val_add : (a.add b).val = a.val + b.val := by
  rw [add, val_mk _ _ (Nat.mul_pos a.den_pos b.den_pos), val, val,
    div_add_div _ _ a.pos.ne' b.pos.ne']
  push_cast
  ring

@[simp] theorem val_mul : (a.mul b).val = a.val * b.val := by
  rw [mul, val_mk _ _ (Nat.mul_pos a.den_pos b.den_pos), val, val,
    div_mul_div_comm]
  push_cast
  rfl

@[simp] theorem val_inv : a.inv.val = a.val⁻¹ := by
  rw [show a.val = a.n / (a.den : ℝ) from rfl, inv, inv_div]
  split
  next h => simp [h]
  next h =>
    rw [val_mk _ _ (Int.natAbs_pos.mpr h), show (a.n.natAbs : ℝ) = |(a.n : ℝ)| by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
    split
    next hn =>
      push_cast
      rw [abs_of_nonneg (by exact_mod_cast hn)]
    next hn =>
      push_cast
      rw [abs_of_nonpos (by exact_mod_cast (not_le.mp hn).le), neg_div_neg_eq]

@[simp] theorem val_pow (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp only [pow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [val_mk _ _ (pow_pos a.den_pos k), val, div_pow, Nat.cast_pow (α:=ℝ)]
  congr 1
  by_cases h : a.n < 0
  · have hn : (a.n : ℝ) ≤ 0 := by exact_mod_cast h.le
    simp only [h, true_and, ← Nat.odd_iff]
    split
    next hk =>
      push_cast
      rw [abs_of_nonpos hn, hk.neg_pow, neg_neg]
    next hk =>
      push_cast
      rw [abs_of_nonpos hn, (Nat.not_odd_iff_even.mp hk).neg_pow]
  · have hn : 0 ≤ (a.n : ℝ) := by exact_mod_cast not_lt.mp h
    rw [ite_eq_right (fun hh => h hh.1)]
    push_cast
    rw [abs_of_nonneg hn]

end Q
end OAI.NumberTheory.Beal.Numerics
end
end

section
-- module Solutions.OAIQ852BL.Beal_Numerics_Interval
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Interval rules for `beal_num`.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

@[simp] theorem Q.lt_spec (a b : Q) : a.lt b = true ↔ a.val < b.val := by
  simp only [lt, Bool.not_eq_true', ← Bool.not_eq_true, Q.ble_spec, not_le]

variable {x y : ℝ} {a b : I}

theorem P.neg (hx : P x a) : P (-x) a.neg := by
  simpa [P,I.neg] using And.intro hx.2 hx.1

theorem P.add (hx : P x a) (hy : P y b) : P (x+y) (a.add b) := by
  simp only [P,I.add,Q.val_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem P.sub (hx : P x a) (hy : P y b) : P (x-y) (a.sub b) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem P.max (hx : P x a) (hy : P y b) : P (max x y) (a.max b) := by
  simp only [P,I.max,Q.val_max]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

theorem P.zero : P 0 (I.exact Q.zero) := by simp [P,I.exact]

private theorem P.scale (hx : P x a) (q : Q) : P (x*q.val) (a.scale q) := by
  simp only [I.scale,Q.ble_spec,Q.val_zero]
  split
  next h =>
    simp only [P,Q.val_mul]
    exact ⟨mul_le_mul_of_nonneg_right hx.1 h, mul_le_mul_of_nonneg_right hx.2 h⟩
  next h =>
    simp only [P,Q.val_mul]
    have h' := (not_le.mp h).le
    exact ⟨mul_le_mul_of_nonpos_right hx.2 h', mul_le_mul_of_nonpos_right hx.1 h'⟩

theorem P.mul (hx : P x a) (hy : P y b) : P (x*y) (a.mul b) := by
  simp only [P,I.mul,I.hull,Q.val_min,Q.val_max]
  have hl := hx.scale b.l
  have hu := hx.scale b.u
  rcases le_total 0 x with h|h
  · exact ⟨(min_le_left ..).trans (hl.1.trans (mul_le_mul_of_nonneg_left hy.1 h)),
      (mul_le_mul_of_nonneg_left hy.2 h).trans (hu.2.trans (le_max_right ..))⟩
  · exact ⟨(min_le_right ..).trans (hu.1.trans (mul_le_mul_of_nonpos_left hy.2 h)),
      (mul_le_mul_of_nonpos_left hy.1 h).trans (hl.2.trans (le_max_left ..))⟩

theorem P.inv (hx : P x a) (h : a.away = true) : P x⁻¹ a.inv := by
  simp only [P,I.inv,Q.val_inv]
  simp only [I.away,Bool.or_eq_true,Q.lt_spec,Q.val_zero] at h
  rcases h with h|h
  · exact ⟨inv_anti₀ (h.trans_le hx.1) hx.2, inv_anti₀ h hx.1⟩
  · have hx' := hx.2.trans_lt h
    exact ⟨(inv_le_inv_of_neg h hx').mpr hx.2,
      (inv_le_inv_of_neg hx' (hx.1.trans_lt hx')).mpr hx.1⟩

theorem P.div (hx : P x a) (hy : P y b) (h : b.away = true) : P (x/y) (a.div b) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv h)

theorem P.one : P 1 (I.exact Q.one) := by simp [P,I.exact]

theorem P.natCast (n : Nat) : P n (I.exact (Q.nat n)) := by simp [P,I.exact]

theorem P.sci (n : Nat) (s : Bool) (e : Nat) :
    P (OfScientific.ofScientific n s e) (I.exact (Q.sci n s e)) := by
  rw [NNRatCast.ofScientific_eq_ite]
  simp only [P,I.exact,Q.sci]
  split
  · rw [Q.val_mk _ _ (by positivity), NNRat.cast_divNat]
    simp
  · simp

theorem P.le (hx : P x a) (hy : P y b) (h : a.u.ble b.l = true) : x ≤ y :=
  hx.2.trans (((Q.ble_spec ..).mp h).trans hy.1)

end OAI.NumberTheory.Beal.Numerics
end
end

section
-- module Solutions.OAIQ852BL.Beal_Numerics_Exp
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Elementary transcendental bounds for `beal_num`.

Compute exp from below by flooring a tangent, then repeatedly
squaring and flooring; this is simple and runs on natural number
primitives. For log we verify guesses using exp.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

open Real

namespace Q

theorem step_le {d n : Nat} (hd : 0 < d) :
    (step d n : ℝ) / d ≤ ((n : ℝ) / d)^2 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have : (step d n : ℝ) * d ≤ (n : ℝ) * n := by
    exact_mod_cast Nat.div_mul_le_self (n*n) d
  field_simp
  simpa only [sq] using this

theorem sqs_le {d n : Nat} {x : ℝ} (hd : 0 < d)
    (h : (n : ℝ) / d ≤ exp x) (k : Nat) :
    (sqs d n k : ℝ) / d ≤ exp (x * 2^k) := by
  induction k with
  | zero => simpa [sqs]
  | succ k ih =>
    rw [sqs, pow_succ, ← mul_assoc, mul_two, exp_add, ← sq]
    exact (step_le hd).trans (pow_le_pow_left₀ (by positivity) ih _)

theorem floorScaled_le (a : Q) {d : Nat} (hd : 0 < d) :
    (a.floorScaled d : ℝ) / d ≤ Max.max a.val 0 := by
  by_cases hn : 0 ≤ a.n
  · apply le_max_of_le_left
    rw [val, div_le_div_iff₀ (by positivity) a.pos]
    have h : (a.floorScaled d : ℝ) * a.den ≤ (a.n.toNat : ℝ) * d := by
      exact_mod_cast Nat.div_mul_le_self (a.n.toNat * d) a.den
    rwa [← Int.cast_natCast (R:=ℝ) a.n.toNat, Int.toNat_of_nonneg hn] at h
  · simp [floorScaled, Int.toNat_of_nonpos (not_le.mp hn).le]

theorem expLower_le (a : Q) (k prec : Nat) :
    (a.expLower k prec).val ≤ exp a.val := by
  have hd := Nat.succ_pos prec
  rw [expLower, val_mk _ _ hd, Int.cast_natCast]
  have hl : ((a.tangent k).floorScaled (prec+1) : ℝ) / (prec+1 : Nat) ≤
      exp (a.val / 2^k) := by
    refine (floorScaled_le _ hd).trans (max_le ?_ (exp_pos _).le)
    simpa [tangent,div_eq_mul_inv] using add_one_le_exp (a.val / 2^k)
  simpa only [div_mul_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)] using sqs_le hd hl k

end Q

variable {a : I} {x : ℝ}

theorem P.exp (hx : P x a) (k p : Nat) (h : a.expOK k p = true) :
    P (Real.exp x) (a.exp k p) := by
  simp only [P,I.exp,Q.val_inv]
  refine ⟨(Q.expLower_le ..).trans (exp_le_exp.mpr hx.1), ?_⟩
  simp only [I.expOK,Q.lt_spec,Q.val_zero] at h
  have hh := inv_anti₀ h (Q.expLower_le ..)
  rw [Q.val_neg, exp_neg, inv_inv] at hh
  exact (exp_le_exp.mpr hx.2).trans hh

theorem P.log (hx : P x a) (k p : Nat) (b : I) (h : a.logOK k p b = true) :
    P (Real.log x) b := by
  simp only [I.logOK,Bool.and_eq_true,Q.lt_spec,Q.ble_spec,Q.val_zero,Q.val_one,Q.val_mul] at h
  rcases h with ⟨⟨ha,h₁⟩,h₂⟩
  have hp := ha.trans_le hx.1
  rw [P, le_log_iff_exp_le hp, log_le_iff_le_exp hp]
  refine ⟨?_, hx.2.trans (h₂.trans (Q.expLower_le ..))⟩
  have hh := h₁.trans (mul_le_mul (Q.expLower_le ..) hx.1 ha.le (exp_pos _).le)
  rw [Q.val_neg, exp_neg, ← div_eq_inv_mul, one_le_div (exp_pos _)] at hh
  exact hh

theorem P.sqrt (hx : P x a) (b : I) (h : a.sqrtOK b = true) :
    P (Real.sqrt x) b := by
  simp only [I.sqrtOK,Bool.and_eq_true,Q.ble_spec,Q.val_pow,Q.val_max,Q.val_zero] at h
  rcases h with ⟨⟨hl,h₀⟩,hu⟩
  refine ⟨?_, (Real.sqrt_le_iff).mpr ⟨h₀,hx.2.trans hu⟩⟩
  rcases le_max_iff.mp hl with h|h
  · exact le_trans (by nlinarith only [h] : b.l.val ≤ 0) (sqrt_nonneg _)
  · exact Real.le_sqrt_of_sq_le (h.trans hx.1)

end OAI.NumberTheory.Beal.Numerics
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_FiberNumbers
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber

open Shape

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma expense_six : six.expense 1 ≤ 3.002 := by
  simp [expense, s, delta, e, d, k, n, budget, q, totalLoss]
  exact (@OAI.NumberTheory.Beal.Numerics.P.le (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real (@Semiring.toMonoid Real (@Ring.toSemiring Real Real.instRing)))))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_1)))
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 3002) Bool.true (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 353134627537412867792572543873136331747234251557199853038748001866164581919106194091052739091060928803702685484503954688104648675469349180257987192684544)) (nat_lit 117637474971267598453599004729741844532785573529672640872055783540954808308292991816117518942962180647609990210834190051893745157117756312853993960243200)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 353134627537412867794106176797696907466438561902803996212211281123481830462247365609080201501940915476446671327880306892239768189032375530925888523730944)) (nat_lit 117637474971267598453599004729741844532785573529672640872055783540954808308292991816117518942962180647609990210834190051893745157117756312853993960243200))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3002)) (nat_lit 1000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3002)) (nat_lit 1000))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)
    (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real (@Semiring.toMonoid Real (@Ring.toSemiring Real Real.instRing)))))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real
    (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2)))
    (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 74248839232821387689209267483420149673195292586638247002874440659265750461878809639701687548600806499703324672)) (nat_lit 42200374534217315813639104473558399710656795800696372676771634644719380920028120468488341377226312632605081600)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 74248839232821387689687941098464569316269848000479562061471129704408197639915256217461353564475369873653891072)) (nat_lit 42200374534217315813639104473558399710656795800696372676771634644719380920028120468488341377226312632605081600))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3463454377441035288079625206920982483173376)) (nat_lit 2787593149816327892691964784081045188247552)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3463454377441035288084347573403852128387072)) (nat_lit 2787593149816327892691964784081045188247552))) (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real
    (@Semiring.toMonoid Real (@Ring.toSemiring Real Real.instRing)))))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8)
    (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068436)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068437)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 43256205881712888352892831914772468956307152525287873822466730416739678226706762068656128)) (nat_lit 35745107616953414904918099085552747882220285838559367191033348339195838847775836366438400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 43256205881712888353268006953841703933918485498910949737602794194104134435550244926128128)) (nat_lit 35745107616953414904918099085552747882220285838559367191033348339195838847775836366438400)))
    (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790215)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790216)) (nat_lit 1267650600228229401496703205376))) (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real (@Semiring.toMonoid Real (@Ring.toSemiring Real Real.instRing))))))))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real (@Semiring.toMonoid Real (@Ring.toSemiring Real Real.instRing)))))))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real (@Semiring.toMonoid Real (@Ring.toSemiring Real Real.instRing))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790215)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790216)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 23945242826029513411849172299223580994042798784118783) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068436)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068437)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.max (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)
    (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real
    (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 0)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 0)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 43256205881712888352892831914772468956307152525287873822466730416739678226706762068656128)) (nat_lit 35745107616953414904918099085552747882220285838559367191033348339195838847775836366438400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 43256205881712888353268006953841703933918485498910949737602794194104134435550244926128128)) (nat_lit 35745107616953414904918099085552747882220285838559367191033348339195838847775836366438400))) OAI.NumberTheory.Beal.Numerics.P.zero (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2115336215711718099099)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2115336215711718099100)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 17610178494156622231884938399157436256867852234966107290891481776127)) (nat_lit 30277283854710191175651432959055249291682339927657869485614406041600)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 17610178494156622231592798637056685093713734325594413755163138326527)) (nat_lit 30277283854710191175651432959055249291682339927657869485614406041600))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3))) (nat_lit 72) (nat_lit 383123885216472214589586756787577295904684780545900543) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2115336215711718099099)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2115336215711718099100)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))))
    (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1286291025240936011465114827930794178219578496156214023246260994048)) (nat_lit 302772838547101911756514329590552492916823399276578694856144060416)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1286291025240936011468036225551801689851119675249930958603544428544)) (nat_lit 302772838547101911756514329590552492916823399276578694856144060416))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 483)) (nat_lit 100)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 483)) (nat_lit 100))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1))
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3198330518774122844098)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3198330518774122844102)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 394761191358677554021153507333204515942825984)) (nat_lit 256458569783102166127660760135456157318774784)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 394761191358677554022759111937380195315482624)) (nat_lit 256458569783102166127660760135456157318774784))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real
    (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422049)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422051)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422049)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422051)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real
    (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 197380595679338777010576753666602257971412992)) (nat_lit 256458569783102166127660760135456157318774784)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 197380595679338777011379555968690097657741312)) (nat_lit 256458569783102166127660760135456157318774784))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 396592984327991232668152)) (nat_lit 217228858212003679830016)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 396592984327991232668648)) (nat_lit 217228858212003679830016))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1246766938254953744340)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1246766938254953744341)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.mul
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 248)) (nat_lit 184)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 248))
    (nat_lit 184))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422049)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422051)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 23)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31))
    (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422049)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422051)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 23)) (nat_lit 8))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1246766938254953744340)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1246766938254953744341)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 483) Bool.true (nat_lit 2)))))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2)))
    (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 2361183241434822606848)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 2361183241434822606848))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 3002) Bool.true (nat_lit 3)) (@Eq.refl Bool Bool.true))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma valid_six : six.Valid 3 0.40026 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap] <;> first
                                                                                 | exact
                                                                                     (@OAI.NumberTheory.Beal.Numerics.P.le (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 40026) Bool.true (nat_lit 5)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_3)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.minM.q852aux_2))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 40026)) (nat_lit 100000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 40026)) (nat_lit 100000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 9)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 9))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 40026) Bool.true (nat_lit 5)) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_3)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.minM.q852aux_2))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_3)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.minM.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (@Eq.refl Bool Bool.true))) (@Eq.refl Bool Bool.true))
                                                                                 | exact
                                                                                     (@OAI.NumberTheory.Beal.Numerics.P.le (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 40026) Bool.true (nat_lit 5))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2)
    (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))))
    (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3)
    (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 80052)) (nat_lit 100000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 80052)) (nat_lit 100000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 503774128298316684930498640899335876358839821141249584705352444162930329206727201154053750318952163515381281706853818447932991759969429692820611841931392095844067647006420319829932021256273650451696517063475515212549684411442476369592473248634391407988496494222477522869968008332701597696)) (nat_lit 629305555667797792176140049217275568403431366771046564890355528005185273986488609527736252256346603643545787174050782741831791230262179112989466482799500793182112459133512187799381496612994378844326172525550651852225684992858172037799047236612904041201572708451308210437025708296472887296))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 712444204612163070582244182800931182811585445563795386690639078962315785136895478723486142627279244779115475628115027639427922783912939831388731024301774566889949735466237547156701755903787677638979603820394030250493261435263445758433550518638591890304365609972361168410216446073698779136)) (nat_lit 889972451702136391372018351839889827220418099972143504024295991634533987049765527849805377597160502194356768560680427910666963282548138958943104796622775101616924147456388690169369256011374370028292543848519116892780578642431300224898290944166599341497951991357554671489709254823376846848))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 40026) Bool.true (nat_lit 5)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 40026)) (nat_lit 100000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 40026)) (nat_lit 100000))) (OAI.NumberTheory.Beal.Numerics.P.natCast
    (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 40026) Bool.true (nat_lit 5))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
    (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2)
    (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 436166342345458125625637229110759755296977462286335466602533850371215816056771232046980341417437735567497702424236715782042928000973522675433472)) (nat_lit 793287813890896594665348342387154249556219924866782265506700996868674920046104426398242722986862575817097461995339604651621659466781368688574464)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 452136420149997186727087391130436025661301757965237384264547918281926594805744956648493626027932443463569412754736923451961382599832780647956480)) (nat_lit 822333769250735341441332286053335952835529579909401217758803007297068335423597114189693300605464272675006717827653695759125076588709892381999104))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 198879500382692427958630358765154035032111513848975250162761051683306087492462394592272441419363365265378428416623880658968740122308880044654592)) (nat_lit 793287813890896594665348342387154249556219924866782265506700996868674920046104426398242722986862575817097461995339604651621659466781368688574464))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 271323665761524930165061817699243216817053381271264912947235168513410750121693545541733246654787392848136239300529106265781646852185375316639744)) (nat_lit 1082252103684164210249244047860675615549136621406986645277440085089309862156921017655661345954360282934691904668077432964258446725953037545766912))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))))
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 54520792793182265703204653638844969412122182785791933325316731296401977007096404005872542677179716945937212803029589472755366000121690334429184))
    (nat_lit 34490774516995504115884710538571923893748692385512272413334825950811953045482801147749683608124459818134672260666939332679202585512233421242368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 56517052518749648340885923891304503207662719745654673033068489785240824350718119581061703253491555432946176594342115431495172824979097580994560)) (nat_lit 35753642141336319193101403741449389253718677387365270337339261186829058061895526703899708721976707507608987731637117206918481590813473581826048))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2)
    (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 27260396396591132851602326819422484706061091392895966662658365648200988503548202002936271338589858472968606401514794736377683000060845167214592))
    (nat_lit 34490774516995504115884710538571923893748692385512272413334825950811953045482801147749683608124459818134672260666939332679202585512233421242368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 28258526259374824170442961945652251603831359872827336516534244892620412175359059790530851626745777716473088297171057715747586412489548790497280)) (nat_lit 35753642141336319193101403741449389253718677387365270337339261186829058061895526703899708721976707507608987731637117206918481590813473581826048))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2)
    (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 61751170913586636967487037357994408599809783778408239075993191599012941549031003150685954946714318291103278662181734069056885585573078588456960)) (nat_lit 34490774516995504115884710538571923893748692385512272413334825950811953045482801147749683608124459818134672260666939332679202585512233421242368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 64012168400711143363544365687101640857550037260192606853873506079449470237254586494430560348722485224082076028808174922666068003303022372323328)) (nat_lit 35753642141336319193101403741449389253718677387365270337339261186829058061895526703899708721976707507608987731637117206918481590813473581826048)))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))))
    (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3)
    (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 51668028664221626118165174500601569558970621830872106029508991800823530263001032376385708127388642765584182804480)) (nat_lit 27208423607250879603838054280032137443700692290989136602702931711613066635112366924430323541963474453144553914368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 53559835430735567180217709041851617651026231573708709593262028203053473074617670034839825118082430955777557528576)) (nat_lit 28204650504562683667740443911660203549308436849754786489427991134237412614957015677573925062557895440472681218048))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348852)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348853)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.mul (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5774866010870269714057106601511910858868042616211791)) (nat_lit 5986310706507378352962293074805895248510699696029696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5986310706507378352962293074805895248510699696029696)) (nat_lit 6205497375590955216340613651380927963427501490332889))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8947052376100978558489847923005971795815964299316226718433280))
    (nat_lit 4545107152168721832283315805900152840557208090982893179895808)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8947052376100978558489847923007239446416192528717723421638656)) (nat_lit 4545107152168721832283315805898885189956979861581396476690432))) (@OAI.NumberTheory.Beal.Numerics.P.exp (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 339635044167191787579)) (nat_lit 9444732965739290427392)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 339635044167191787578)) (nat_lit 9444732965739290427392))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))) (@OAI.NumberTheory.Beal.Numerics.P.div
    (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 339635044167191787579)) (nat_lit 4722366482869645213696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 339635044167191787578)) (nat_lit 4722366482869645213696))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.neg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real
    (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 339635044167191787579)) (nat_lit 4722366482869645213696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 339635044167191787580)) (nat_lit 4722366482869645213696))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 339635044167191787579)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 339635044167191787580)) (nat_lit 1180591620717411303424)))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast
    (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 339635044167191787579)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 339635044167191787580)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 5986310706507378352962293074805895248510699696029695) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7057979836470822515791270037655)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7057979836470822515791270037656)) (nat_lit 1267650600228229401496703205376))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046557))
    (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046558)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7057979836470822515791270037655)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7057979836470822515791270037656)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046557)) (nat_lit 1267650600228229401496703205376))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046558)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 9)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 9))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real
    (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
    (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1)
    (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast
    (nat_lit 3)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.div
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348852)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348853)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))) OAI.NumberTheory.Beal.Numerics.P.one)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real
    (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 24859937547836553494828794845644254379013939231121906270345131460413260936557799324034055177420420658172303552077985082371092515288610005581824)) (nat_lit 34490774516995504115884710538571923893748692385512272413334825950811953045482801147749683608124459818134672260666939332679202585512233421242368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 33915458220190616270632727212405402102131672658908114118404396064176343765211693192716655831848424106017029912566138283222705856523171914579968)) (nat_lit 47054439290615835228228002080898939806484200930738549794671308047361298354648739898072232432798273171073561072525105781054715075041436415033344))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat
    (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 12429968773918276747414397422822127189506969615560953135172565730206630468278899662017027588710210329086151776038992541185546257644305002790912)) (nat_lit 34490774516995504115884710538571923893748692385512272413334825950811953045482801147749683608124459818134672260666939332679202585512233421242368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 16957729110095308135316363606202701051065836329454057059202198032088171882605846596358327915924212053008514956283069141611352928261585957289984)) (nat_lit 47054439290615835228228002080898939806484200930738549794671308047361298354648739898072232432798273171073561072525105781054715075041436415033344))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))))
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 46920743290913780863299107961394051083255662001073225548507391681018583513761700809766711196834670147220824036705931873864748843156538424033280)) (nat_lit 34490774516995504115884710538571923893748692385512272413334825950811953045482801147749683608124459818134672260666939332679202585512233421242368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 64012168400711143363544365687101640857550037260192606853873506079449470237254586494430560348722485224082076028808174922666068003303022372323328)) (nat_lit 47054439290615835228228002080898939806484200930738549794671308047361298354648739898072232432798273171073561072525105781054715075041436415033344)))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real
    (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1)
    (instOfNatNat (nat_lit 1))))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 39259211986344976686206576686612527480334314101347874503043971251838723801287078197126639899994109003061411184640)) (nat_lit 27208423607250879603838054280032137443700692290989136602702931711613066635112366924430323541963474453144553914368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 53559835430735567180217709041851617651026231573708709593262028203053473074617670034839825118082430955777557528576)) (nat_lit 37119407573462352365726405352564301841901683575992595866090256173713818719965490490666193795932474780716414009344))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348852)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348853)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.mul (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))))
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4387949274915688488834103708264672691702625983158413)) (nat_lit 5986310706507378352962293074805895248510699696029696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5986310706507378352962293074805895248510699696029696)) (nat_lit 8166893833460148768365427536405800750177457479980392))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8947052376100978558489847923005971795815964299316226718433280)) (nat_lit 4545107152168721832283315805900152840557208090982893179895808)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8947052376100978558489847923007239446416192528717723421638656)) (nat_lit 4545107152168721832283315805898885189956979861581396476690432))) (@OAI.NumberTheory.Beal.Numerics.P.exp (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 2933659969004688061326))
    (nat_lit 9444732965739290427392)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 2933659969004688061324)) (nat_lit 9444732965739290427392))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 2933659969004688061326))
    (nat_lit 4722366482869645213696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 2933659969004688061324)) (nat_lit 4722366482869645213696))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.neg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061325)) (nat_lit 4722366482869645213696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061327)) (nat_lit 4722366482869645213696))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061325)) (nat_lit 1180591620717411303424))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061327)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 12)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 12)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 12)) (nat_lit 72) (nat_lit 1532495540865888858358347027150309183618739122183602175) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061325)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061327)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 5986310706507378352962293074805895248510699696029695) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.sqrt (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)))
    (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7057979836470822515791270037655)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7057979836470822515791270037656)) (nat_lit 1267650600228229401496703205376))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046557)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046558)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7057979836470822515791270037655)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7057979836470822515791270037656)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))
    (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046557)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046558)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 9)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 9))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
    (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 2)) (nat_lit 3))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
    (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348852)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348853)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))) OAI.NumberTheory.Beal.Numerics.P.one)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real
    (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_4)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one)
    (@Eq.refl Bool Bool.true))) (@Eq.refl Bool Bool.true))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma expense_four : four.expense 1 ≤ 2.020 := by
  simp [expense, s, delta, e, d, k, n, budget, q, totalLoss]
  exact (@OAI.NumberTheory.Beal.Numerics.P.le (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (Real.sqrt (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21)
    (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))
    (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2)))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2020) Bool.true (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 56874281197141102055802173397539637829254710163502015640774780272794102698249814491436325572878159710878631249169669991335689453568))
    (nat_lit 28159926580914525917593269057703193863026314046785637091575183240617247657400885233999740061995167590051629486326755026388018790400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 56874281197141102056070054035887278181810854044073299395459819063528957933502364867876718164805294736461209416172932671525269536768)) (nat_lit 28159926580914525917593269057703193863026314046785637091575183240617247657400885233999740061995167590051629486326755026388018790400))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2020)) (nat_lit 1000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2020)) (nat_lit 1000))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (Real.sqrt (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real
    (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast)
    (nat_lit 483) Bool.true (nat_lit 2)))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31641176192751055049984225452521504045136309515957006719364846830830987489545145471663903043974413986018885632)) (nat_lit 23852385606296743720752537311141704184284275887350123686870923929623997911320242003928192952345307140168089600)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31641176192751055050190925422654321618282140262843029131031598918506135134606338312060122459920248170224812032)) (nat_lit 23852385606296743720752537311141704184284275887350123686870923929623997911320242003928192952345307140168089600))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (Real.sqrt (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real
    (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 12796941884897653856486691892433047781890768975878499116975723742273516835090328000135168)) (nat_lit 20203756479147582337562403830964596629081031126142251021018849061284604566134168381030400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 12796941884897653856644660329935883561937646017404004765454066385374340501971794466439168)) (nat_lit 20203756479147582337562403830964596629081031126142251021018849061284604566134168381030400))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2535301200456458802993406410752)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 2535301200456458802993406410752)) (nat_lit 1267650600228229401496703205376))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2535301200456458802993406410752)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2535301200456458802993406410752)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.max (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real
    (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real
    (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 0)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 0)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 12796941884897653856486691892433047781890768975878499116975723742273516835090328000135168)) (nat_lit 20203756479147582337562403830964596629081031126142251021018849061284604566134168381030400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 12796941884897653856644660329935883561937646017404004765454066385374340501971794466439168)) (nat_lit 20203756479147582337562403830964596629081031126142251021018849061284604566134168381030400))) OAI.NumberTheory.Beal.Numerics.P.zero (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1636647506585939924452)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1636647506585939924454)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 12884566965112424321132995574209465645454538881431935625850538426367)) (nat_lit 17113247396140542838411679498596445251820453002589230578825533849600)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 12884566965112424321028182071776371716689321005550488326772430471167)) (nat_lit 17113247396140542838411679498596445251820453002589230578825533849600))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2))) (nat_lit 72) (nat_lit 383123885216472214589586756787577295904684780545900543) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1636647506585939924452)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1636647506585939924454)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))))
    (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 697724179582463975883954164040113649208382491210740480698767900672)) (nat_lit 171132473961405428384116794985964452518204530025892305788255338496)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 697724179582463975885002299064444588496034669969554953689548980224)) (nat_lit 171132473961405428384116794985964452518204530025892305788255338496))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 483)) (nat_lit 100)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 483)) (nat_lit 100))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1))
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2278732838367019982110)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2278732838367019982112)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 311209067140033661476434986553062205232775168)) (nat_lit 144954843790449050419982168772214349788872704)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 311209067140033661477077228394732476981837824)) (nat_lit 144954843790449050419982168772214349788872704))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real
    (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991055)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991056)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991055)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991056)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real
    (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 155604533570016830738217493276531102616387584)) (nat_lit 144954843790449050419982168772214349788872704)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 155604533570016830738538614197366238490918912)) (nat_lit 144954843790449050419982168772214349788872704))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 191413558422829678497240)) (nat_lit 122781528554610775556096)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 191413558422829678497408)) (nat_lit 122781528554610775556096))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 573186459104688517980)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 573186459104688517981)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.mul
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 168)) (nat_lit 104)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 168))
    (nat_lit 104))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991055)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991056)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 13)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21))
    (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991055)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991056)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 13)) (nat_lit 8))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (nat_lit 72) (nat_lit 23945242826029513411849172299223580994042798784118783) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 573186459104688517980)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 573186459104688517981)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 483) Bool.true (nat_lit 2)))))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2))
    (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 2020) Bool.true (nat_lit 3)) (@Eq.refl Bool Bool.true))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma expense_three : three.expense 1 ≤ 1.586 := by
  simp [expense, s, delta, e, d, k, n, budget, q, totalLoss]
  exact (@OAI.NumberTheory.Beal.Numerics.P.le (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real (@Semiring.toMonoid Real (@Ring.toSemiring Real Real.instRing)))))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2)))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 1586) Bool.true (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat
    (nat_lit 48083258987739497060891634051480674195593015237367589092249474892567483841899532495555000211115417514174880446164089228260334895104)) (nat_lit 30326074779446412526638905139064978006336030511922993790927120412972420554124030251999720066764026635440216369890351566879404851200)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 48083258987739497061207219461040908035590664192561156255303082235077039324525824719854640798865193023765314999072042522730251157504)) (nat_lit 30326074779446412526638905139064978006336030511922993790927120412972420554124030251999720066764026635440216369890351566879404851200))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1586)) (nat_lit 1000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1586)) (nat_lit 1000))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real (@Semiring.toMonoid Real (@Ring.toSemiring Real Real.instRing)))))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real
    (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))))
    (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13308988148992421460587067045164826372641532035170096179863405458739628209037913514680791257677425419116085248)) (nat_lit 12843592249544400465020597013691686868460763939342374292930497500566768106095514925192103897416703844705894400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13308988148992421460709843719153492449923642027681342574763205570967723426781028058976290008502394596200808448)) (nat_lit 12843592249544400465020597013691686868460763939342374292930497500566768106095514925192103897416703844705894400))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 2361183241434822606848)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 2361183241434822606848))) (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
    (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real (@Semiring.toMonoid Real (@Ring.toSemiring Real Real.instRing)))))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real
    (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068436)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068437)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5297279686938747314187635324314067404584115605606903920161670255954501237505768609021952)) (nat_lit 10878945796464082797148986678211705877197478298691981319010149494537863997149167589785600)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5297279686938747314282416386815768872612241830522207309248675841814995437634648488804352)) (nat_lit 10878945796464082797148986678211705877197478298691981319010149494537863997149167589785600)))
    (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790215)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790216)) (nat_lit 1267650600228229401496703205376))) (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real (@Semiring.toMonoid Real (@Ring.toSemiring Real Real.instRing))))))))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real (@Semiring.toMonoid Real (@Ring.toSemiring Real Real.instRing)))))))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real (@Semiring.toMonoid Real (@Ring.toSemiring Real Real.instRing))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790215)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790216)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 23945242826029513411849172299223580994042798784118783) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068436)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068437)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.max (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)
    (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real
    (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 0)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 0)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5297279686938747314187635324314067404584115605606903920161670255954501237505768609021952)) (nat_lit 10878945796464082797148986678211705877197478298691981319010149494537863997149167589785600)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5297279686938747314282416386815768872612241830522207309248675841814995437634648488804352)) (nat_lit 10878945796464082797148986678211705877197478298691981319010149494537863997149167589785600))) OAI.NumberTheory.Beal.Numerics.P.zero (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1))
    (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 5636550129643682665525811744646024307044732668043015430919791050751))
    (nat_lit 9214825520998753836067827422321162827903320847548047234752210534400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 5636550129643682665461139583570285499934279085052335182552447844351)) (nat_lit 9214825520998753836067827422321162827903320847548047234752210534400))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 388710571367802983626817947051651921517283070256140527129333858304)) (nat_lit 92148255209987538360678274223211628279033208475480472347522105344)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 388710571367802983627464668662409309588387606086047329613007290368)) (nat_lit 92148255209987538360678274223211628279033208475480472347522105344)))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 483)) (nat_lit 100)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 483)) (nat_lit 100))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1484260232048919810450)) (nat_lit 1180591620717411303424))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1484260232048919810452)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 231121570090995239581112594074236063575965696)) (nat_lit 78052608194857180995375013954269265270931456)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 231121570090995239581528162324728592354770944)) (nat_lit 78052608194857180995375013954269265270931456))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 742130116024459905225)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 742130116024459905226)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast
    (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 8))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 15)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 23945242826029513411849172299223580994042798784118783)
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 742130116024459905225)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 742130116024459905226)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1)
    (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 115560785045497619790556297037118031787982848)) (nat_lit 78052608194857180995375013954269265270931456)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 115560785045497619790764081162364296177385472)) (nat_lit 78052608194857180995375013954269265270931456))) (OAI.NumberTheory.Beal.Numerics.P.natCast
    (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 89055613922935188627000)) (nat_lit 66113130760175032991744)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 89055613922935188627120)) (nat_lit 66113130760175032991744))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 157646043235238145817)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 157646043235238145816)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real
    (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 120)) (nat_lit 56)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 120)) (nat_lit 56))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 742130116024459905225)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 742130116024459905226)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 1)))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 15)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 15)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 8))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 15)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 15)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 23945242826029513411849172299223580994042798784118783) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 742130116024459905225)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 742130116024459905226)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7)) (nat_lit 8))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
    (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 15) (@instOfNatAtLeastTwo Real (nat_lit 15) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat
    (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 15)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 157646043235238145817)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 157646043235238145816)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 483) Bool.true (nat_lit 2)))))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 1586) Bool.true (nat_lit 3)) (@Eq.refl Bool Bool.true))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma valid_four : four.Valid 4 0.54638 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap] <;> first
                                                                                 | exact
                                                                                     (@OAI.NumberTheory.Beal.Numerics.P.le (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 54638) Bool.true (nat_lit 5)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_1)) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_2))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 54638)) (nat_lit 100000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 54638)) (nat_lit 100000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 24)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 24))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 54638) Bool.true (nat_lit 5)) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_1)) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_2))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 6)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 6))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 4))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_1)) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 5)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 6)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (@Eq.refl Bool Bool.true))) (@Eq.refl Bool Bool.true))
                                                                                 | exact
                                                                                     (@OAI.NumberTheory.Beal.Numerics.P.le (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 54638) Bool.true (nat_lit 5))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real
    (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 109276)) (nat_lit 100000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 109276)) (nat_lit 100000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 36699984229087718975082551771366747611979070100849515291806631944866184177764500388076926633624743363463059522235946896613564321515881197656859414608653500684873958570688056551716694922369896727913318229387500711923092123997037916061696)) (nat_lit 33584071372648935685142724294433537985688520280736487998871369231954044706399329445916997716412734610922628067970746132038144404058966064278254652852166343236638150352644744130851463515080287252109894381777630667887601126873067616731136)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 43643882365718768469916861620621944465157390744276498124769660519515879129046471355378787320284033957585043192630373567660401719730561993381572227560203910379462510328675976157044918133317088548577879723007827197848143759575067794604032)) (nat_lit 39938416627113315212795264186982043349297224665326505826692820219731558692614379864144432402904920223130020213199507178793142666607533769933883063979739920708960743232792223837880106364838410418965326073735890376459643781805482149150720))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
    (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 54638) Bool.true (nat_lit 5)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 54638)) (nat_lit 100000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 54638)) (nat_lit 100000))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 54638) Bool.true (nat_lit 5))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))
    (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4)
    (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
    (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 52429483331695714646288774287162352775851826711766801531196376170454274957962114848230735872)) (nat_lit 74900901524127882021063663305108559535112606043917587490756703349936655032137048058971029504)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 52429483331695714646288774287330781005293917233478410728643651995003713693998594883468656640)) (nat_lit 74900901524127882021063663305087669340537239170335541983556268236103866393217871752112111616))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 176121363313218589879920819524001444705559089892376946883925775726407886452226522676889289224268900552211641177931451961622519657895316015808512)) (nat_lit 448380068720941553506501237001435010618733001011659541373352737360555389591276414920745886905617977635750739388670211324829633611659034476150784)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 209444778356058758615588363993609186209441342292993971400795258741047769561286122585347577272495658529070196904418041344279692900174137762250752)) (nat_lit 533216767948352717010816342015249441324473675423968356324873677079105040371699687726417732127492936716371026048732044426654263200622644738129920))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2)
    (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2)
    (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6553685416461964330786096785895294096981478338970850191399547021306784369745264356028841984))
    (nat_lit 5761607809548298617004897177316043041162508157224429806981284873072050387087465235305463808)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6553685416461964330786096785916347625661739654184801341080456499375464211749824360433582080)) (nat_lit 5761607809548298617004897177314436103118249166948887844888943710469528184093682442470162432))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real
    (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3276842708230982165393048392947647048490739169485425095699773510653392184872632178014420992)) (nat_lit 5761607809548298617004897177316043041162508157224429806981284873072050387087465235305463808)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3276842708230982165393048392958173812830869827092400670540228249687732105874912180216791040)) (nat_lit 5761607809548298617004897177314436103118249166948887844888943710469528184093682442470162432))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real
    (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))))) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 9038450517779280782397945570263690089653247326709854902681058383725442571960097413319884800)) (nat_lit 5761607809548298617004897177316043041162508157224429806981284873072050387087465235305463808)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 9038450517779280782397945570272609915949118994041288515429171960157260289968594622686953472)) (nat_lit 5761607809548298617004897177314436103118249166948887844888943710469528184093682442470162432))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 7363915224921120748492055099380264976205897566095953153228800)) (nat_lit 4545107152168721832283315805900152840557208090982893179895808)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7363915224921120748492055099381532626806125795497449856434176)) (nat_lit 4545107152168721832283315805898885189956979861581396476690432))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1227397415873442102514811127871)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1227397415873442102514811127872)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100675)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100676)) (nat_lit 1267650600228229401496703205376))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046557)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 3585457342386312954798844046558)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100675)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100676)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046557)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046558))
    (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 16)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 16))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real
    (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 4))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 4))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
    (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4))
    (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 4))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real
    (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1227397415873442102514811127871)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1227397415873442102514811127872)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))) OAI.NumberTheory.Beal.Numerics.P.one)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)))
    (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 22015170414152323734990102440500180588194886236547118360490721965800985806528315334611161153033612569026455147241431495202814957236914501976064)) (nat_lit 34490774516995504115884710538571923893748692385512272413334825950811953045482801147749683608124459818134672260666939332679202585512233421242368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 26180597294507344826948545499201148276180167786624246425099407342630971195160765323168447159061957316133774613052255168034961612521767220281344)) (nat_lit 41016674457565593616216641693480726255728744263382181255759513621469618490130745209724440932884072055105463542210157263588789476970972672163840))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 11007585207076161867495051220250090294097443118273559180245360982900492903264157667305580576516806284513227573620715747601407478618457250988032))
    (nat_lit 34490774516995504115884710538571923893748692385512272413334825950811953045482801147749683608124459818134672260666939332679202585512233421242368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13090298647253672413474272749600574138090083893312123212549703671315485597580382661584223579530978658066887306526127584017480806260883610140672)) (nat_lit 41016674457565593616216641693480726255728744263382181255759513621469618490130745209724440932884072055105463542210157263588789476970972672163840))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real
    (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 45498359724071665983379761758822014187846135503785831593580186933712445948746958815055264184641266102647899834287655080280610064130690672230400)) (nat_lit 34490774516995504115884710538571923893748692385512272413334825950811953045482801147749683608124459818134672260666939332679202585512233421242368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 54106973104819266029690914443081300393818828156694304468309217292785104087711127871308664512415050713172350848736284847606270283231856282304512)) (nat_lit 41016674457565593616216641693480726255728744263382181255759513621469618490130745209724440932884072055105463542210157263588789476970972672163840))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)))
    (@OAI.NumberTheory.Beal.Numerics.P.mul (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 37068971415174493953491272490609300059936219915894840518666972216905866540375990780032611132645572691322365542400))
    (nat_lit 27208423607250879603838054280032137443700692290989136602702931711613066635112366924430323541963474453144553914368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 44082684552757994320391154997131759126746343898553121518274004977545033961503672424699549185274917598147165290496)) (nat_lit 32356450941750747550802586920481041542432193220672147006378700254611351289219652388905189174576867086796943523840))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1227397415873442102514811127871)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1227397415873442102514811127872)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.mul (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5033867213696985713397871829280066530202891582314998)) (nat_lit 5986310706507378352962293074805895248510699696029696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5986310706507378352962293074805895248510699696029696)) (nat_lit 7118963284795540288163096489619554862853043850696120))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7363915224921120748492055099380264976205897566095953153228800)) (nat_lit 4545107152168721832283315805900152840557208090982893179895808)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7363915224921120748492055099381532626806125795497449856434176)) (nat_lit 4545107152168721832283315805898885189956979861581396476690432))) (@OAI.NumberTheory.Beal.Numerics.P.exp (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 818323753292969962226)) (nat_lit 4722366482869645213696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 818323753292969962225)) (nat_lit 4722366482869645213696))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 818323753292969962226)) (nat_lit 2361183241434822606848)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 818323753292969962225)) (nat_lit 2361183241434822606848))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.neg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 2361183241434822606848)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 2361183241434822606848))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat
    (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 5986310706507378352962293074805895248510699696029695) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100675)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100676)) (nat_lit 1267650600228229401496703205376))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046557)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046558)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100675)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100676)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8))
    (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046557)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046558)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 16)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15)) (nat_lit 16))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat
    (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 4))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 5)) (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 4))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 4))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real
    (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1227397415873442102514811127871)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1227397415873442102514811127872)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))) OAI.NumberTheory.Beal.Numerics.P.one)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real
    (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true))) (@Eq.refl Bool Bool.true))

lemma d_three : three.d = 3 := by simp [d, k, s, n]
lemma d_four : four.d = 4 := by simp [d, k, s, n] <;> norm_num
lemma d_six : six.d = 6 := by simp [d, k, s, n] <;> norm_num

end OAI.NumberTheory.Beal.Cyclic.Fiber
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimitiveSum
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shared interface for estimates on primitive sums -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real

variable {a b c k m : ℕ}

namespace PrimitiveSum

lemma a_le (h : PrimitiveSum a b c) : a ≤ b+c := by have := h.eqn; omega

end PrimitiveSum

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Rational
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

namespace Fiber

variable {F : Fiber} {T U V m u v : ℕ} {r j : ℝ}

private lemma ν_nonneg (p : Nat.Primes) (U : ℕ) : 0 ≤ ν p U :=
  Nat.cast_nonneg _

private lemma ν_order (p : Nat.Primes) (full : Full u U) :
    ν p U = 0 ∨ (u : ℝ) ≤ ν p U := by
  by_cases hd : p.val ∣ U
  · exact .inr (Nat.cast_le.mpr (full _ p.property hd))
  · left; simp [ν, Nat.factorization_eq_zero_of_not_dvd hd]

private lemma ν_min (p : Nat.Primes) (h : PrimitiveSum T U V) :
    min (ν p U) (ν p V) = 0 := by
  unfold ν
  rw [← Nat.cast_min]
  change ((((U.factorization ⊓ V.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd h.b_pos.ne' h.c_pos.ne', h.bc.gcd_eq_one]
  simp

private lemma pays_int (p : Nat.Primes) (pos : 0 < U) {X : ℤ} (absEq : X.natAbs = U)
    (full : Full u U) (nn : 0 ≤ r) (rate : 1 ≤ r*u + u / F.d) :
    F.Pays (X : PadicAlgCl p.val) (ν p U) (r * ν p U) := by
  have ne : X ≠ 0 := by omega
  have one : JExact (X : PadicAlgCl p.val) (ν p U) (ν p U - 1) := by
    rw [ν, Nat.factorization_def U p.property, ← absEq]
    exact .intCast ne
  refine ⟨ν_nonneg p U, one, ?_⟩
  rcases ν_order p full with e | large
  · simpa [e] using (JBound.intCast X).exact one.val
  · have := F.d_pos
    exact one.mono (sub_le_sub_left (rate.trans (by gcongr)) _)

private lemma signed (h : PrimitiveSum T U V) (full : Full m T) (hm : 2 ≤ m) :
    ∃ X Y : ℤ, X.natAbs = U ∧ Y.natAbs = V ∧ X - Y = T ∧ X ≠ -Y := by
  have ne : U ≠ V := by
    rintro rfl
    have u : U = 1 := by simpa using h.bc
    have t : T = 2 := by have := h.eqn; have := h.a_pos; omega
    rw [t] at full
    have lo := hm.trans (full 2 Nat.prime_two (dvd_refl _))
    simp [Nat.prime_two.factorization] at lo
  rcases h.eqn with e | e | e
  · exact ⟨U, -(V:ℤ), by omega⟩
  · exact ⟨U, V, by omega⟩
  · exact ⟨-(U:ℤ), -(V:ℤ), by omega⟩

private lemma on_PrimSum (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full m T) (fU : Full u U) (fV : Full v V)
    (good : F.Valid m j) (nn : 0 ≤ r)
    (rateU : 1 ≤ r*u + u / F.d) (rateV : F.d ≤ v)
    {A : ℝ} (big : 9 ≤ A)
    (top : log ((U : ℝ) ^ (2 / F.d) + (V : ℝ) ^ (2 / F.d)) ≤ A) :
    j * log T - r * log U ≤ A + F.expense 1 := by
  have m3 : 3 ≤ m := by exact_mod_cast good.min_three
  obtain ⟨X,Y,absX,absY,diff,opp⟩ := signed h fT (by omega)
  have fam : F.Family (fun _ : Unit => (X : Qbar)) (fun _ => (Y : Qbar)) := by
    have x : (X : Qbar) ≠ 0 := by exact_mod_cast show X ≠ 0 from by have := h.b_pos; omega
    have y : (Y : Qbar) ≠ 0 := by exact_mod_cast show Y ≠ 0 from by have := h.c_pos; omega
    have xy : (X : Qbar) ≠ Y := by exact_mod_cast show X ≠ Y from by have := h.a_pos; omega
    exact ⟨fun _ => x, fun _ => y, fun _ => xy, fun _ _ => by exact_mod_cast opp, by simp⟩
  rw [← Fintype.card_unit]
  refine bound global good fam
    (((HasPrimeSum.factorization T).const_mul j).sub
      ((HasPrimeSum.factorization U).const_mul r)) big ?_ ?_
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    rw [arch, norm, norm, absX, absY]
    exact top
  · intro p σ
    rw [map_intCast, map_intCast]
    have inp : F.Input m j (X : PadicAlgCl p.val) Y (j * ν p T - r * ν p U) := by
      have tax := mul_nonneg nn (ν_nonneg p U)
      refine .mk (pays_int p h.b_pos absX fU nn rateU) ?_ (ν_min p h) ?_
        (ν_order p fT) tax le_rfl
      · exact (pays_int p h.c_pos absY fV (le_refl 0)
          (by simpa using (one_le_div F.d_pos).mpr rateV)).mono (by simpa using tax)
      · rw [← Int.cast_sub, diff, Int.cast_natCast, ν, Nat.factorization_def _ p.property]
        exact .natCast h.a_pos.ne'
    exact ⟨fun _ => _, fun _ => inp, by simp [ν]⟩

private lemma c6 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 3 T) (fU : Full 5 U) (fV : Full 6 V) :
    0.40026 * log T ≤
      log ((U : ℝ) ^ ((1:ℝ)/3) + (V : ℝ) ^ ((1:ℝ)/3)) + 3.002 + log U / 30 := by
  let A := log ((U : ℝ) ^ ((1:ℝ)/3) + (V : ℝ) ^ ((1:ℝ)/3))
  change _ ≤ A + _ + _
  rcases le_total 9 A with big | small
  · have g : six.Valid (3 : ℕ) 0.40026 := by exact_mod_cast valid_six
    have b := on_PrimSum global h fT fU fV g
      (show (0:ℝ) ≤ 1/30 from by norm_num)
      (by norm_num [d_six]) (by norm_num [d_six]) big
      (by rw [show 2 / six.d = 1/3 by norm_num [d_six]])
    linarith only [b, expense_six]
  · have tp := h.a_pos
    have a : (1/3)*log T ≤ A := by
      rw [← log_rpow (by positivity : 0 < (T : ℝ))]
      refine log_le_log (by positivity) (le_trans ?_
        (rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)))
      gcongr
      exact_mod_cast h.a_le
    linarith only [a,small, log_natCast_nonneg U]

private lemma bitlog {n : ℕ} (h : 2^n ≤ T) : n * log 2 ≤ log T := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)

private lemma c4 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (eq : T = U + V) :
    T < 2^74 := by
  by_contra! ge
  have low : 74 * log 2 ≤ log T := by exact_mod_cast bitlog ge
  have g : four.Valid (4 : ℕ) 0.54638 := by exact_mod_cast valid_four
  have tp := h.a_pos
  have up := h.b_pos
  have big : 9 ≤ (log 2 + log T)/2 := by linarith only [low,log_two_gt_d9]
  have top : log ((U : ℝ) ^ (2/four.d) + (V : ℝ) ^ (2/four.d))
      ≤ (log 2 + log T)/2 := by
    rw [show 2/four.d = 1/2 by norm_num [d_four], ← sqrt_eq_rpow,
      ← sqrt_eq_rpow, ← log_mul (by norm_num) (by positivity),
      ← log_sqrt (by positivity), eq, Nat.cast_add]
    refine log_le_log (by positivity) (le_sqrt_of_sq_le ?_)
    linarith only [sq_nonneg (√(U:ℝ) - √(V:ℝ)),
      sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V)]
  have b := on_PrimSum global h fT fU fV g le_rfl
    (by norm_num [d_four]) (by norm_num [d_four]) big top
  linarith only [b, expense_four, low, log_two_gt_d9]

private lemma c3 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 7 T) (fU : Full 3 U) (fV : Full 3 V)
    (le : max U V ≤ 2*T) :
    max T (max U V) < 2^112 := by
  by_contra! ge
  have tp := h.a_pos
  have up := h.b_pos
  have low : 112 * log 2 ≤ log 2 + log T := by
    have l := bitlog (show 2^112 ≤ 2*T from ge.trans (max_le (by omega) le))
    push_cast at l
    rwa [log_mul (by norm_num) (by positivity)] at l
  have big : 9 ≤ log 2 + (2/3)*(log 2 + log T) := by
    linarith only [low,log_two_gt_d9]
  have top : log ((U : ℝ) ^ (2/three.d) + (V : ℝ) ^ (2/three.d))
      ≤ log 2 + (2/3)*(log 2 + log T) := by
    rw [d_three, ← log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (T:ℝ)≠0),
      ← log_rpow (by positivity), ← log_mul (by norm_num) (by positivity)]
    apply log_le_log (by positivity)
    rw [two_mul]
    obtain ⟨u,v⟩ := max_le_iff.mp le
    gcongr
    · exact_mod_cast u
    · exact_mod_cast v
  have g : three.Valid (7 : ℕ) 0.70260 := by exact_mod_cast valid_three_q852
  have b := on_PrimSum global h fT fU fV g le_rfl
    (by norm_num [d_three]) (by norm_num [d_three]) big top
  linarith only [b, expense_three, low, log_two_gt_d9]

end Fiber

theorem rationalBounds_q852_oai (global : Global Shape.Local) : RationalBounds where
  c4_lt h fT fU fV := by
    rcases h.eqn with e|e|e
    · have := Fiber.c4 global h fT fU fV e
      omega
    · have := Fiber.c4 global h.bac_q852 fU fT fV e
      omega
    · have := Fiber.c4 global h.cab_q852 fV fT fU e
      omega
  c6 := Fiber.c6 global
  c3_lt := Fiber.c3 global

end OAI.NumberTheory.Beal.Cyclic
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Cyclic.rationalBounds_q852_oai := @OAI.NumberTheory.Beal.Cyclic.rationalBounds_q852_oai
