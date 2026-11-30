-- Prove2me | solution 1 for PriceCapacities.LowerBound.theorem_11_1
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-28T15:34:15.30068+00:00
-- url     : https://prove2.me/submissions/8530f719-fad6-4f91-8f74-cfd7c994766b

import Definitions.hex_c8.hex_93.Def_PriceCapacities_LowerBound_UnconstrainedModel
import Theorems.hex_76.hex_af.Thm_PriceCapacities_LowerBound_lemma_11_3_general
import Theorems.hex_d6.hex_66.Thm_PriceCapacities_LowerBound_lemma_11_5
import Theorems.hex_f7.hex_e5.Thm_PriceCapacities_LowerBound_lemma_11_5_baseline
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.LinearCombination
section
noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u

namespace WeightedPointSet

variable {X : Type u}

@[simp] theorem mem_support (P : WeightedPointSet X) (x : X) :
    x ∈ P.support ↔ 0 < P.weight x := by
  simp only [support, Finsupp.mem_support_iff]
  exact ⟨fun hx => lt_of_le_of_ne (P.nonneg x) (Ne.symm hx), ne_of_gt⟩

@[simp] theorem weight_eq_zero (P : WeightedPointSet X) (x : X) :
    P.weight x = 0 ↔ x ∉ P.support := by
  simp only [support, Finsupp.notMem_support_iff]

@[simp] theorem mass_eq_sum (P : WeightedPointSet X) :
    P.mass = ∑ x ∈ P.support, P.weight x := by
  simp [mass, sum]

theorem sum_nonneg (P : WeightedPointSet X) {f : X → ℝ}
    (hf : ∀ x ∈ P.support, 0 ≤ f x) : 0 ≤ P.sum f := by
  exact Finset.sum_nonneg fun x hx => mul_nonneg (P.nonneg x) (hf x hx)

theorem mass_nonneg (P : WeightedPointSet X) : 0 ≤ P.mass :=
  P.sum_nonneg (by intros; norm_num)

theorem sum_sub (P : WeightedPointSet X) (f g : X → ℝ) :
    P.sum (fun x => f x - g x) = P.sum f - P.sum g := by
  simp [sum, mul_sub, Finset.sum_sub_distrib]

theorem sum_const_mul (P : WeightedPointSet X) (c : ℝ) (f : X → ℝ) :
    P.sum (fun x => c * f x) = c * P.sum f := by
  simp [sum, ← Finset.mul_sum, mul_left_comm]

@[simp] theorem sum_const (P : WeightedPointSet X) (c : ℝ) :
    P.sum (fun _ => c) = P.mass * c := by
  simp [sum, ← Finset.sum_mul]

@[simp] theorem ofFinset_weight (s : Finset X) (x : X) :
    (ofFinset s).weight x = if x ∈ s then 1 else 0 := rfl

@[simp] theorem ofFinset_support (s : Finset X) : (ofFinset s).support = s := by
  classical
  ext x
  simp only [mem_support, ofFinset_weight]
  split_ifs <;> simp_all

theorem ofFinset_sum (s : Finset X) (f : X → ℝ) :
    (ofFinset s).sum f = ∑ x ∈ s, f x := by
  classical
  simp [sum, ofFinset_weight]

def IsIntegral (P : WeightedPointSet X) : Prop :=
  ∀ x, ∃ m : ℕ, P.weight x = (m : ℝ)

end WeightedPointSet

theorem squaredDistance_nonneg {I : Type*} [Fintype I] (x y : I → ℝ) :
    0 ≤ squaredDistance x y := Finset.sum_nonneg (by intros; exact sq_nonneg _)

end CapacitatedCoresets
end
end

section
noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u}

theorem finiteMin_le {I : Type*} [Fintype I] (f : I → ℝ) (i : I) :
    finiteMin f ≤ f i := by
  exact csInf_le (Set.finite_range f).bddBelow ⟨i, rfl⟩

theorem le_finiteMin {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) (a : ℝ) (h : ∀ i, a ≤ f i) : a ≤ finiteMin f := by
  apply le_csInf (Set.range_nonempty f)
  rintro _ ⟨i, rfl⟩
  exact h i

theorem finiteMin_attained {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    ∃ i, f i = finiteMin f := by
  exact (Set.range_nonempty f).csInf_mem (Set.finite_range f)

namespace Assignment

variable {P : WeightedPointSet X} {k : ℕ} {h : Fin k → ℝ}

end Assignment

theorem euclideanCost_nonneg {d k : ℕ} (z : ℝ) (C : Fin k → Euclidean d)
    (x : Euclidean d) (i : Fin k) : 0 ≤ euclideanCost z C x i :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

structure EuclideanEmbedding (r d : ℕ) where
  toFun : Euclidean r → Euclidean d
  map_add : ∀ v w, toFun (v + w) = toFun v + toFun w
  map_smul : ∀ (a : ℝ) v, toFun (a • v) = a • toFun v
  normSq_map : ∀ v, normSq (toFun v) = normSq v

instance {r d : ℕ} : CoeFun (EuclideanEmbedding r d)
    (fun _ => Euclidean r → Euclidean d) := ⟨EuclideanEmbedding.toFun⟩

variable {I : Type*} [Fintype I]

theorem dot_comm (x y : I → ℝ) : dot x y = dot y x := by
  simp [dot, mul_comm]

theorem dot_add_right (x y z : I → ℝ) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_sub_right (x y z : I → ℝ) : dot x (y - z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

theorem dot_smul_right (c : ℝ) (x y : I → ℝ) : dot x (c • y) = c * dot x y := by
  simp [dot, ← Finset.mul_sum, mul_left_comm]

theorem dot_neg_right (x y : I → ℝ) : dot x (-y) = -dot x y := by
  simp [dot]

theorem normSq_nonneg (x : I → ℝ) : 0 ≤ normSq x := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem squaredDistance_eq (x y : I → ℝ) :
    squaredDistance x y = normSq x + normSq y - 2 * dot x y := by
  unfold squaredDistance normSq dot
  calc
    ∑ i, (x i - y i) ^ 2 = ∑ i, (x i * x i + y i * y i - 2 * (x i * y i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]

theorem average_nonneg {A : Type*} [Fintype A] {f : A → ℝ}
    (h : ∀ a, 0 ≤ f a) : 0 ≤ average f := by
  exact div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

theorem average_mono {A : Type*} [Fintype A] {f g : A → ℝ}
    (h : ∀ a, f a ≤ g a) : average f ≤ average g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

@[simp] theorem average_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    average (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average, h]

theorem average_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    average (fun a => f a + g a) = average f + average g := by
  simp [average, Finset.sum_add_distrib, add_div]

theorem average_sum (f : I → T → ℝ) :
    average (fun t => ∑ i, f i t) = ∑ i, average (f i) := by
  simp only [average, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem exists_ge_average [Nonempty T] (f : T → ℝ) :
    ∃ t, average f ≤ f t := by
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hN : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  refine ⟨t, (div_le_iff₀ hN).2 ?_⟩
  calc
    ∑ a, f a ≤ ∑ _a : T, f t := Finset.sum_le_sum (fun a _ => ht a (Finset.mem_univ a))
    _ = f t * (Fintype.card T : ℝ) := by simp [mul_comm]

theorem row_selection_abs (e : I → J → ℝ) (δ : ℝ)
    (h : ∀ s : I → Finset J, |∑ i, ∑ j ∈ s i, e i j| ≤ δ) :
    ∑ i, ∑ j, |e i j| ≤ 2 * δ := by
  let p : I → Finset J := fun i => Finset.univ.filter (fun j => 0 ≤ e i j)
  let n : I → Finset J := fun i => Finset.univ.filter (fun j => e i j < 0)
  have hp := (abs_le.mp (h p)).2
  have hn := (abs_le.mp (h n)).1
  have heq : (∑ i, ∑ j, |e i j|) =
      (∑ i, ∑ j ∈ p i, e i j) - ∑ i, ∑ j ∈ n i, e i j := by
    simp only [p, n, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases he : 0 ≤ e i j
    · simp [he, not_lt.mpr he, abs_of_nonneg he]
    · have he' := lt_of_not_ge he
      simp [he, he', abs_of_neg he']
  linarith

theorem sum_cell_average_le [Nonempty T] (e : I → J → T → ℝ) (δ : ℝ)
    (h : ∀ θ : I → T, ∀ s : I → Finset J,
      |∑ i, ∑ j ∈ s i, e i j (θ i)| ≤ δ) :
    ∑ i, ∑ j, average (fun t => |e i j t|) ≤ 2 * δ := by
  choose θ hθ using fun i => exists_ge_average (fun t => ∑ j, |e i j t|)
  calc
    ∑ i, ∑ j, average (fun t => |e i j t|) =
        ∑ i, average (fun t => ∑ j, |e i j t|) := by simp_rw [average_sum]
    _ ≤ ∑ i, ∑ j, |e i j (θ i)| := Finset.sum_le_sum (fun i _ => hθ i)
    _ ≤ 2 * δ := row_selection_abs _ δ (h θ)

theorem card_filter_partition {A : Type*} [Fintype A] (p : A → Prop)
    [DecidablePred p] [DecidablePred (fun a => ¬ p a)] :
    ((Finset.univ.filter p).card : ℝ) +
      ((Finset.univ.filter (fun a => ¬ p a)).card : ℝ) = Fintype.card A := by
  have h : (∑ a : A, if p a then (1 : ℝ) else 0) +
      (∑ a : A, if ¬ p a then (1 : ℝ) else 0) = Fintype.card A := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ a : A, ((if p a then (1 : ℝ) else 0) + (if ¬ p a then (1 : ℝ) else 0))) =
          ∑ _a : A, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hp : p a <;> simp [hp]
      _ = _ := by simp
  simpa only [← Finset.sum_filter, Finset.sum_const, one_mul, nsmul_eq_mul, mul_one] using h

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def positiveKernel {I : Type*} [Fintype I] (α ell β : ℝ) (u v : I → ℝ) : ℝ :=
  β ^ α - (β - 2 * ell * max (dot u v) 0) ^ α

theorem kernel_evenization {I : Type*} [Fintype I]
    (α ell β : ℝ) (u v : I → ℝ) :
    (positiveKernel α ell β u v + positiveKernel α ell β u (-v)) / 2 =
      evenKernel α ell β u v := by
  by_cases h : 0 ≤ dot u v
  · simp [positiveKernel, evenKernel, dot_neg_right,
      max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · have h' : dot u v ≤ 0 := le_of_lt (lt_of_not_ge h)
    simp [positiveKernel, evenKernel, dot_neg_right,
      max_eq_right h', max_eq_left (neg_nonneg.mpr h'), abs_of_nonpos h']
    <;> ring

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {k : ℕ}

theorem ordinaryCost_nonneg [Nonempty (Fin k)] (P : WeightedPointSet X)
    {c : X → Fin k → ℝ} (hc : ∀ x i, 0 ≤ c x i) : 0 ≤ ordinaryCost P c := by
  exact P.sum_nonneg fun x _ => le_finiteMin _ _ (hc x)

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem squaredDistance_eq_zero_iff {d : ℕ} (x y : Euclidean d) :
    squaredDistance x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : (x i - y i) ^ 2 ≤ squaredDistance x y :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i)
    rw [h] at hi
    have hz : (x i - y i) ^ 2 = 0 := le_antisymm hi (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · rintro rfl
    simp [squaredDistance]

theorem euclideanDistance_pos {d : ℕ} {x y : Euclidean d} (h : x ≠ y) :
    0 < euclideanDistance x y := by
  apply Real.sqrt_pos.mpr
  exact lt_of_le_of_ne (squaredDistance_nonneg x y)
    (Ne.symm (fun hz => h ((squaredDistance_eq_zero_iff x y).mp hz)))

theorem euclideanCost_self {d k : ℕ} (z : ℝ) (hz : 0 < z)
    (C : Fin k → Euclidean d) (i : Fin k) : euclideanCost z C (C i) i = 0 := by
  simp [euclideanCost, euclideanDistance, squaredDistance, Real.zero_rpow (ne_of_gt hz)]

theorem finiteMin_pos {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ)
    (hf : ∀ i, 0 < f i) : 0 < finiteMin f := by
  obtain ⟨i, hi⟩ := finiteMin_attained f
  rw [← hi]
  exact hf i

theorem unconstrainedCost_zero_of_covered {d k : ℕ} [Nonempty (Fin k)]
    (P : WeightedPointSet (Euclidean d)) (z : ℝ) (hz : 0 < z)
    (C : Fin k → Euclidean d)
    (hcover : ∀ x ∈ P.support, ∃ i, C i = x) : unconstrainedCost P z C = 0 := by
  have hm (x : Euclidean d) (hx : x ∈ P.support) : finiteMin (euclideanCost z C x) = 0 := by
    obtain ⟨i, rfl⟩ := hcover x hx
    apply le_antisymm
    · have := finiteMin_le (euclideanCost z C (C i)) i
      simpa [euclideanCost_self z hz C i] using this
    · exact le_finiteMin _ 0 (euclideanCost_nonneg z C (C i))
  unfold unconstrainedCost ordinaryCost WeightedPointSet.sum
  apply Finset.sum_eq_zero
  intro x hx
  change P.weight x * finiteMin (euclideanCost z C x) = 0
  rw [hm x hx, mul_zero]

theorem unconstrainedCost_pos_of_uncovered {d k : ℕ} [Nonempty (Fin k)]
    (P : WeightedPointSet (Euclidean d)) (z : ℝ) (C : Fin k → Euclidean d)
    (p : Euclidean d) (hp : p ∈ P.support) (huncovered : ∀ i, p ≠ C i) :
    0 < unconstrainedCost P z C := by
  have hmin : 0 < finiteMin (euclideanCost z C p) := by
    apply finiteMin_pos
    intro i
    exact Real.rpow_pos_of_pos (euclideanDistance_pos (huncovered i)) _
  have hterm : 0 < P.weight p * finiteMin (euclideanCost z C p) :=
    mul_pos ((P.mem_support p).mp hp) hmin
  have hs : P.weight p * finiteMin (euclideanCost z C p) ≤ unconstrainedCost P z C := by
    apply Finset.single_le_sum _ hp
    intro x hx
    exact mul_nonneg (P.nonneg x) (le_finiteMin _ 0 (euclideanCost_nonneg z C x))
  exact hterm.trans_le hs

theorem zero_positive_incompatible {p ε : ℝ} (hp : 0 < p) (hε : ε < 1) :
    ¬ |0 - p| ≤ ε * p := by
  intro h
  rw [zero_sub, abs_neg, abs_of_pos hp] at h
  nlinarith

theorem support_size_ge_distinct_input {d : ℕ} (P : Finset (Euclidean d))
    (hP : P.Nonempty) (outside : Euclidean d) (houtside : outside ∉ P)
    (Q : WeightedPointSet (Euclidean d)) (z ε : ℝ) (hz : 0 < z) (hε : ε < 1)
    (hcore : IsUnconstrainedCoreset (WeightedPointSet.ofFinset P) Q P.card z ε) :
    P.card ≤ Q.supportSize := by
  by_contra hsmall
  have hsmall' : Q.supportSize < P.card := lt_of_not_ge hsmall
  by_cases hQ : Q.support.Nonempty
  · have hm : 0 < Q.supportSize := Finset.card_pos.mpr hQ
    let e : Q.support ≃ Fin Q.supportSize :=
      Fintype.equivFinOfCardEq (by simp [WeightedPointSet.supportSize])
    let C : Fin Q.supportSize → Euclidean d := fun i => (e.symm i : Euclidean d)
    letI : Nonempty (Fin Q.supportSize) := ⟨⟨0, hm⟩⟩
    have hCcover : ∀ x ∈ Q.support, ∃ i, C i = x := by
      intro x hx
      refine ⟨e ⟨x, hx⟩, ?_⟩
      simp [C]
    have hCinside (i : Fin Q.supportSize) : C i ∈ Q.support := (e.symm i).property
    have hQcost := unconstrainedCost_zero_of_covered Q z hz C hCcover
    have hn : ¬ P ⊆ Q.support := by
      intro hsub
      have hc := Finset.card_le_card hsub
      exact (not_le_of_gt hsmall') hc
    obtain ⟨p, hp, hpQ⟩ := Finset.not_subset.mp hn
    have hPcost : 0 < unconstrainedCost (WeightedPointSet.ofFinset P) z C := by
      apply unconstrainedCost_pos_of_uncovered _ z C p (by simpa using hp)
      intro i heq
      exact hpQ (heq.symm ▸ hCinside i)
    have h := hcore Q.supportSize hm (le_of_lt hsmall') C
    rw [hQcost] at h
    exact zero_positive_incompatible hPcost hε h
  · obtain ⟨p, hp⟩ := hP
    let C : Fin 1 → Euclidean d := fun _ => outside
    have hCcover : ∀ x ∈ Q.support, ∃ i, C i = x := by
      intro x hx
      exact False.elim (hQ ⟨x, hx⟩)
    have hQcost := unconstrainedCost_zero_of_covered Q z hz C hCcover
    have hPcost : 0 < unconstrainedCost (WeightedPointSet.ofFinset P) z C := by
      apply unconstrainedCost_pos_of_uncovered _ z C p (by simpa using hp)
      intro i heq
      have heq' : p = outside := heq
      apply houtside
      rw [← heq']
      exact hp
    have h := hcore 1 (by norm_num) (Finset.card_pos.mpr ⟨p, hp⟩) C
    rw [hQcost] at h
    exact zero_positive_incompatible hPcost hε h

def linePoint {k : ℕ} (i : Fin k) : Euclidean 1 := fun _ => (i.val : ℝ)

theorem linePoint_injective (k : ℕ) : Function.Injective (@linePoint k) := by
  intro i j hij
  apply Fin.ext
  have hval : (i.val : ℝ) = (j.val : ℝ) := congrFun hij 0
  exact_mod_cast hval

theorem elementary_unconstrained_lower_bound (k : ℕ) (hk : 1 ≤ k)
    (z ε : ℝ) (hz : 0 < z) (hε : ε < 1) :
    ∃ d : ℕ, ∃ P : Finset (Euclidean d), P.card = k ∧
      ∀ Q : WeightedPointSet (Euclidean d),
        IsUnconstrainedCoreset (WeightedPointSet.ofFinset P) Q k z ε → k ≤ Q.supportSize := by
  let P : Finset (Euclidean 1) := Finset.univ.image (@linePoint k)
  have hcard : P.card = k := by
    simpa [P] using Finset.card_image_of_injective Finset.univ (linePoint_injective k)
  have hkpos : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < 1) hk
  have hP : P.Nonempty := Finset.card_pos.mp (by simpa [hcard] using hkpos)
  let outside : Euclidean 1 := fun _ => -1
  have hout : outside ∉ P := by
    intro h
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
    have hval : (i.val : ℝ) = -1 := congrFun heq 0
    have hnonneg : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    linarith
  refine ⟨1, P, hcard, ?_⟩
  intro Q hcore
  have hcore' : IsUnconstrainedCoreset (WeightedPointSet.ofFinset P) Q P.card z ε := by
    rw [hcard]
    exact hcore
  simpa [hcard] using support_size_ge_distinct_input P hP outside hout Q z ε hz hε hcore'

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def l2Equiv (d : ℕ) : Euclidean d ≃ EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm

theorem euclideanDistance_eq_dist {d : ℕ} (x y : Euclidean d) :
    euclideanDistance x y = dist (l2Equiv d x) (l2Equiv d y) := by
  rw [EuclideanSpace.dist_eq]
  simp only [l2Equiv, WithLp.equiv_symm_apply, PiLp.toLp_apply, Real.dist_eq, sq_abs]
  rfl

theorem euclideanDistance_nonneg {d : ℕ} (x y : Euclidean d) :
    0 ≤ euclideanDistance x y := Real.sqrt_nonneg _

@[simp] theorem euclideanDistance_self {d : ℕ} (x : Euclidean d) :
    euclideanDistance x x = 0 := by rw [euclideanDistance_eq_dist, dist_self]

theorem euclideanDistance_comm {d : ℕ} (x y : Euclidean d) :
    euclideanDistance x y = euclideanDistance y x := by
  simp only [euclideanDistance_eq_dist, dist_comm]

theorem euclideanDistance_triangle {d : ℕ} (x y z : Euclidean d) :
    euclideanDistance x z ≤ euclideanDistance x y + euclideanDistance y z := by
  simp only [euclideanDistance_eq_dist]
  exact dist_triangle _ _ _

theorem abs_euclideanDistance_sub_le {d : ℕ} (x y c : Euclidean d) :
    |euclideanDistance x c - euclideanDistance y c| ≤ euclideanDistance x y := by
  have h₁ := euclideanDistance_triangle x y c
  have h₂ := euclideanDistance_triangle y x c
  rw [euclideanDistance_comm y x] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def nearestDistance {d m : ℕ} (C : Fin m → Euclidean d) (x : Euclidean d) : ℝ :=
  finiteMin (fun j => euclideanDistance x (C j))

theorem nearestDistance_nonneg {d m : ℕ} [Nonempty (Fin m)]
    (C : Fin m → Euclidean d) (x : Euclidean d) : 0 ≤ nearestDistance C x :=
  le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _)

theorem nearestDistance_le {d m : ℕ} (C : Fin m → Euclidean d) (x : Euclidean d)
    (j : Fin m) : nearestDistance C x ≤ euclideanDistance x (C j) := finiteMin_le _ j

theorem nearestDistance_attained {d m : ℕ} [Nonempty (Fin m)]
    (C : Fin m → Euclidean d) (x : Euclidean d) :
    ∃ j, euclideanDistance x (C j) = nearestDistance C x := finiteMin_attained _

theorem abs_nearestDistance_sub_le {d m : ℕ} [Nonempty (Fin m)]
    (C : Fin m → Euclidean d) (x y : Euclidean d) :
    |nearestDistance C x - nearestDistance C y| ≤ euclideanDistance x y := by
  obtain ⟨i, hi⟩ := nearestDistance_attained C x
  obtain ⟨j, hj⟩ := nearestDistance_attained C y
  have h₁ := (nearestDistance_le C x j).trans (euclideanDistance_triangle x y (C j))
  have h₂ := (nearestDistance_le C y i).trans (euclideanDistance_triangle y x (C i))
  rw [hj] at h₁
  rw [hi, euclideanDistance_comm y x] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem finiteMin_euclideanCost_eq {d m : ℕ} [Nonempty (Fin m)]
    (z : ℝ) (hz : 0 ≤ z) (C : Fin m → Euclidean d) (x : Euclidean d) :
    finiteMin (euclideanCost z C x) = nearestDistance C x ^ z := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := nearestDistance_attained C x
    calc
      finiteMin (euclideanCost z C x) ≤ euclideanCost z C x i := finiteMin_le _ i
      _ = nearestDistance C x ^ z := by rw [euclideanCost, hi]
  · apply le_finiteMin
    intro i
    exact Real.rpow_le_rpow (nearestDistance_nonneg C x) (nearestDistance_le C x i) hz

theorem unconstrainedCost_eq_nearest {d m : ℕ} [Nonempty (Fin m)]
    (P : WeightedPointSet (Euclidean d)) (z : ℝ) (hz : 0 ≤ z) (C : Fin m → Euclidean d) :
    unconstrainedCost P z C = P.sum (fun x => nearestDistance C x ^ z) := by
  unfold unconstrainedCost ordinaryCost
  simp_rw [finiteMin_euclideanCost_eq z hz C]

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def powerStabilityConstant (z : ℝ) : ℝ := z * (2 : ℝ) ^ z

theorem powerStabilityConstant_pos (z : ℝ) (hz : 1 ≤ z) : 0 < powerStabilityConstant z :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)

theorem add_one_rpow_bound (z : ℝ) (hz : 0 ≤ z) (a : ℝ) (ha : 0 ≤ a) :
    (a + 1) ^ z ≤ (2 : ℝ) ^ z * (1 + a ^ z) := by
  by_cases ha₁ : a ≤ 1
  · calc
      (a + 1) ^ z ≤ (2 : ℝ) ^ z := Real.rpow_le_rpow (by linarith) (by linarith) hz
      _ ≤ (2 : ℝ) ^ z * (1 + a ^ z) := by
        have hh : 1 ≤ 1 + a ^ z := by linarith [Real.rpow_nonneg ha z]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num) z)
  · have ha₁' : 1 ≤ a := le_of_lt (lt_of_not_ge ha₁)
    calc
      (a + 1) ^ z ≤ (2 * a) ^ z := Real.rpow_le_rpow (by linarith) (by linarith) hz
      _ = (2 : ℝ) ^ z * a ^ z := Real.mul_rpow (by norm_num) ha
      _ ≤ (2 : ℝ) ^ z * (1 + a ^ z) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) z)

theorem rpow_lipschitz_interval (z : ℝ) (hz : 1 ≤ z) (R : ℝ) (hR : 0 < R)
    (a b : ℝ) (ha : a ∈ Set.Icc 0 R) (hb : b ∈ Set.Icc 0 R) :
    |b ^ z - a ^ z| ≤ (z * R ^ (z - 1)) * |b - a| := by
  have hder (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ z) (z * x ^ (z - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr hz)
  have hbound (x : ℝ) (hx : x ∈ Set.Icc 0 R) :
      ‖deriv (fun t : ℝ => t ^ z) x‖ ≤ z * R ^ (z - 1) := by
    rw [(hder x).deriv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1 _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.1 hx.2 (by linarith)) (by linarith)
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hder x).differentiableAt) hbound (convex_Icc 0 R) ha hb
  simpa only [Real.norm_eq_abs] using hh

theorem rpow_perturbation_bound (z : ℝ) (hz : 1 ≤ z) (a b τ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hab : |b - a| ≤ τ) :
    |b ^ z - a ^ z| ≤ powerStabilityConstant z * τ * (1 + a ^ z) := by
  have hR : 0 < a + 1 := by linarith
  have hbR : b ≤ a + 1 := by
    have hh := (abs_le.mp hab).2
    linarith
  have hLip := rpow_lipschitz_interval z hz (a + 1) hR a b
    ⟨ha, by linarith⟩ ⟨hb, hbR⟩
  have hpow : (a + 1) ^ (z - 1) ≤ (a + 1) ^ z :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (show 0 ≤ z by linarith)) hτ
  have hscalar := mul_le_mul_of_nonneg_left
    (add_one_rpow_bound z (by linarith) a ha) (show 0 ≤ z * τ by positivity)
  calc
    |b ^ z - a ^ z| ≤ (z * (a + 1) ^ (z - 1)) * τ :=
      hLip.trans (mul_le_mul_of_nonneg_left hab (by positivity))
    _ ≤ powerStabilityConstant z * τ * (1 + a ^ z) := by
      dsimp only [powerStabilityConstant]
      nlinarith only [hmul, hscalar]

def presentationCost {I : Type*} [Fintype I] {d m : ℕ}
    (p : I → Euclidean d) (z : ℝ) (C : Fin m → Euclidean d) : ℝ :=
  ∑ i, nearestDistance C (p i) ^ z

theorem presentationCost_stability {I : Type*} [Fintype I] {d m : ℕ}
    [Nonempty (Fin m)] (p q : I → Euclidean d) (z : ℝ) (hz : 1 ≤ z)
    (τ : ℝ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hmove : ∀ i, euclideanDistance (q i) (p i) ≤ τ) (C : Fin m → Euclidean d) :
    |presentationCost q z C - presentationCost p z C| ≤
      powerStabilityConstant z * τ * ((Fintype.card I : ℝ) + presentationCost p z C) := by
  have hpoint (i : I) : |nearestDistance C (q i) ^ z - nearestDistance C (p i) ^ z| ≤
      powerStabilityConstant z * τ * (1 + nearestDistance C (p i) ^ z) := by
    exact rpow_perturbation_bound z hz _ _ τ (nearestDistance_nonneg _ _)
      (nearestDistance_nonneg _ _) hτ hτ₁
      ((abs_nearestDistance_sub_le C (q i) (p i)).trans (hmove i))
  unfold presentationCost
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i, (nearestDistance C (q i) ^ z - nearestDistance C (p i) ^ z)| ≤
        ∑ i, |nearestDistance C (q i) ^ z - nearestDistance C (p i) ^ z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, powerStabilityConstant z * τ * (1 + nearestDistance C (p i) ^ z) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {V : Type*} [Fintype V]

theorem dot_add_left (x y z : V → ℝ) : dot (x + y) z = dot x z + dot y z := by
  rw [dot_comm (x + y) z, dot_add_right, dot_comm z x, dot_comm z y]

theorem dot_smul_left (c : ℝ) (x y : V → ℝ) : dot (c • x) y = c * dot x y := by
  rw [dot_comm (c • x) y, dot_smul_right, dot_comm y x]

theorem normSq_add (x y : V → ℝ) :
    normSq (x + y) = normSq x + normSq y + 2 * dot x y := by
  unfold normSq
  rw [dot_add_right, dot_add_left, dot_add_left, dot_comm y x]
  ring

theorem normSq_smul (c : ℝ) (x : V → ℝ) : normSq (c • x) = c ^ 2 * normSq x := by
  unfold normSq
  rw [dot_smul_right, dot_smul_left]
  ring

theorem squaredDistance_eq_normSq_sub (x y : V → ℝ) :
    squaredDistance x y = normSq (x - y) := by
  unfold squaredDistance normSq dot
  apply Finset.sum_congr rfl
  intro i hi
  simp [pow_two]

variable {R B : Type*} [Fintype R] [Fintype B]

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators Topology
namespace CapacitatedCoresets
open Finset Real Filter

theorem unconstrained_mass_error {d k : ℕ} (P Q : WeightedPointSet (Euclidean d))
    (w : Euclidean d) (hw : normSq w = 1) (hk : 1 ≤ k) {z ε : ℝ} (hz : 0 ≤ z)
    (hc : IsUnconstrainedCoreset P Q k z ε) : |Q.mass-P.mass| ≤ ε*P.mass := by
  let F (S : WeightedPointSet (Euclidean d)) (t : ℝ) :=
    S.sum (fun x => (squaredDistance (t • x) w)^(z/2))
  have hzero (S : WeightedPointSet (Euclidean d)) : F S 0 = S.mass := by
    have hsq : squaredDistance 0 w = 1 := by
      rw [squaredDistance_eq]; simp [normSq,dot] at hw ⊢; linarith
    simp only [F,zero_smul,hsq,one_rpow,WeightedPointSet.mass]
  have hcont (S : WeightedPointSet (Euclidean d)) : Continuous (F S) := by
    unfold F WeightedPointSet.sum squaredDistance
    apply continuous_finsetSum
    intro x _
    apply Continuous.const_mul
    apply (Real.continuous_rpow_const (by linarith : 0 ≤ z/2)).comp
    apply continuous_finsetSum
    intro i _
    change Continuous (fun t : ℝ => (t*x i-w i)^2)
    fun_prop
  have hpos (t : ℝ) (ht : 0 < t) : |F Q t-F P t| ≤ ε*F P t := by
    let C : Fin 1 → Euclidean d := fun _ => t⁻¹ • w
    let B := (t^2)^(z/2)
    have hB : 0 ≤ B := Real.rpow_nonneg (sq_nonneg _) _
    have hnorm (S : WeightedPointSet (Euclidean d)) :
        F S t = B*unconstrainedCost S z C := by
      unfold F unconstrainedCost ordinaryCost
      rw [← WeightedPointSet.sum_const_mul]
      apply congrArg S.sum
      funext x
      have heq : finiteMin (euclideanCost z C x) = euclideanCost z C x 0 :=
        le_antisymm (finiteMin_le _ _) (le_finiteMin _ _ (fun i => by rw [Subsingleton.elim i 0]))
      rw [heq, euclideanCost, euclideanDistance, ← Real.rpow_div_two_eq_sqrt z (squaredDistance_nonneg _ _)]
      have hs : squaredDistance (t • x) w = t^2*squaredDistance x (C 0) := by
        dsimp only [C]
        rw [squaredDistance_eq_normSq_sub, squaredDistance_eq_normSq_sub, ← normSq_smul, smul_sub,
          smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      rw [hs,Real.mul_rpow (sq_nonneg _) (squaredDistance_nonneg _ _)]
    rw [hnorm Q, hnorm P, ← mul_sub, abs_mul, abs_of_nonneg hB, mul_left_comm ε B]
    exact mul_le_mul_of_nonneg_left (hc 1 (by decide) hk C) hB
  have ht : Tendsto (fun t => |F Q t-F P t|) (𝓝[>] (0:ℝ)) (𝓝 |F Q 0-F P 0|) :=
    (((hcont Q).continuousAt.sub (hcont P).continuousAt).abs.tendsto).mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun t => ε*F P t) (𝓝[>] (0:ℝ)) (𝓝 (ε*F P 0)) :=
    ((continuousAt_const.mul (hcont P).continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have hlim : |F Q 0 - F P 0| ≤ ε * F P 0 :=
    le_of_tendsto_of_tendsto ht hp (Filter.eventually_iff_exists_mem.mpr
        ⟨Set.Ioi 0, self_mem_nhdsWithin, fun t ht => hpos t ht⟩)
  simpa only [hzero] using hlim

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Real Set

def radialPenalty (α u v : ℝ) : ℝ :=
  let d := ((u+v)/2)^α-(u^α+v^α)/2
  if α < 1 then d else -d

theorem radialPenalty_comm (α u v : ℝ) : radialPenalty α u v = radialPenalty α v u := by
  simp only [radialPenalty, add_comm u v, add_comm (u^α) (v^α)]

theorem radialPenalty_pos {α u v : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hne : u ≠ v) : 0 < radialPenalty α u v := by
  have hsum : (1/2:ℝ)+(1/2)=1 := by norm_num
  by_cases h : α < 1
  · have H := (Real.strictConcaveOn_rpow hα h).2 hu hv hne (by norm_num : (0:ℝ)<1/2)
      (by norm_num : (0:ℝ)<1/2) hsum
    simp only [smul_eq_mul] at H
    rw [show (1/2:ℝ)*u+1/2*v = (u+v)/2 by ring] at H
    simp only [radialPenalty, if_pos h]
    linarith
  · have H := (strictConvexOn_rpow (lt_of_le_of_ne (le_of_not_gt h) hα₁.symm)).2
      hu hv hne (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) hsum
    simp only [smul_eq_mul] at H
    rw [show (1/2:ℝ)*u+1/2*v = (u+v)/2 by ring] at H
    simp only [radialPenalty, if_neg h]
    linarith

private theorem radialPenalty_scale {α x y s : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    radialPenalty α (s*x) (s*y) = s^α*radialPenalty α x y := by
  unfold radialPenalty
  rw [show (s*x+s*y)/2 = s*((x+y)/2) by ring,
    Real.mul_rpow hs (by positivity), Real.mul_rpow hs hx, Real.mul_rpow hs hy]
  split <;> ring

theorem radialPenalty_separated {α : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (4*u ≤ v ∨ 4*v ≤ u) →
      c*(u^α+v^α) ≤ radialPenalty α u v := by
  have hcont : Continuous (fun x : ℝ => radialPenalty α x 1) := by
    unfold radialPenalty
    split <;> fun_prop (disch := positivity)
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) (1/4)).Nonempty from ⟨0,by constructor <;> norm_num⟩) hcont.continuousOn
  have hm₀ := radialPenalty_pos hα hα₁ hm.1 zero_le_one (by linarith [hm.2] : m ≠ 1)
  refine ⟨radialPenalty α m 1/2, by positivity, ?_⟩
  have half (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : 4*u ≤ v) :
      radialPenalty α m 1/2*(u^α+v^α) ≤ radialPenalty α u v := by
    rcases hv.eq_or_lt with e | hv'
    · have eu : u=0 := by linarith
      simp [eu, ← e, radialPenalty, Real.zero_rpow hα.ne']
    let x := u/v
    have hx : 0 ≤ x := div_nonneg hu hv
    have hx₁ : x ≤ 1/4 := (div_le_iff₀ hv').mpr (by linarith)
    have hlow := hmin (show x ∈ Icc (0:ℝ) (1/4) from ⟨hx,hx₁⟩)
    have hxpow := Real.rpow_le_one hx (show x ≤ 1 by linarith) hα.le
    have he : u = v*x := by dsimp [x]; field_simp
    have hscale := radialPenalty_scale (α:=α) hv hx zero_le_one
    rw [mul_one] at hscale
    rw [he, hscale, Real.mul_rpow hv hx]
    have hlocal : radialPenalty α m 1/2*(x^α+1) ≤ radialPenalty α x 1 := by
      apply le_trans _ hlow
      nlinarith only [mul_le_mul_of_nonneg_left hxpow hm₀.le]
    nlinarith only [mul_le_mul_of_nonneg_left hlocal (Real.rpow_nonneg hv α)]
  intro u v hu hv hp
  rcases hp with h | h
  · exact half u v hu hv h
  · rw [radialPenalty_comm α u v, add_comm (u^α)]; exact half v u hv hu h

theorem radialPenalty_budget {I : Type*} (s : Finset I) (w r : I → ℝ) {α n e : ℝ}
    (hmass : |(∑ i ∈ s, w i)-n| ≤ e)
    (hanchor : |(∑ i ∈ s, w i*(r i)^α)-n| ≤ e)
    (hshift : |(∑ i ∈ s, w i*((1+r i)/2)^α)-n| ≤ e) :
    ∑ i ∈ s, w i*radialPenalty α 1 (r i) ≤ 2*e := by
  obtain ⟨hm,hm'⟩ := abs_le.mp hmass
  obtain ⟨ha,ha'⟩ := abs_le.mp hanchor
  obtain ⟨hs,hs'⟩ := abs_le.mp hshift
  have eqsum : ∑ i ∈ s, w i*(((1+r i)/2)^α-(1+(r i)^α)/2) =
      (∑ i ∈ s, w i*((1+r i)/2)^α)-((∑ i ∈ s, w i)+(∑ i ∈ s, w i*(r i)^α))/2 := by
    simp only [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  by_cases h : α < 1
  · simp only [radialPenalty, if_pos h, one_rpow, eqsum]
    linarith
  · simp only [radialPenalty, if_neg h, one_rpow, mul_neg, Finset.sum_neg_distrib, eqsum]
    linarith

theorem radialPenalty_bad {z : ℝ} (hz : 1 ≤ z) (hne : z ≠ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → (t ≤ 1/2 ∨ 2 ≤ t) →
      c*(1+t^z) ≤ radialPenalty (z/2) 1 (t^2) := by
  obtain ⟨c,hc,h⟩ := radialPenalty_separated (show 0 < z/2 by linarith)
    (show z/2 ≠ 1 by intro he; exact hne (by linarith))
  refine ⟨c,hc,fun t ht ht' => ?_⟩
  have hsep : 4*1 ≤ t^2 ∨ 4*t^2 ≤ 1 := by
    rcases ht' with h | h
    · right; nlinarith only [mul_nonneg (show 0 ≤ 1/2-t by linarith)
        (show 0 ≤ 1/2+t by linarith)]
    · left; nlinarith only [mul_nonneg (show 0 ≤ t-2 by linarith) (show 0 ≤ t+2 by linarith)]
  have hp : (t^2)^(z/2) = t^z := by
    rw [← Real.rpow_natCast_mul ht]; norm_num; congr 1; ring
  simpa only [one_rpow, hp] using h 1 (t^2) zero_le_one (sq_nonneg _) hsep

theorem radialPenalty_near {α : ℝ} (hα : 0 < α) (hne : α ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (1/2 : ℝ) 2,
      c*(t-1)^2 ≤ radialPenalty α 1 (t^2) := by
  let σ : ℝ := if α < 1 then -1 else 1
  have hσ : 0 < σ*α*(α-1) := by
    dsimp [σ]; split <;> rename_i h
    · nlinarith only [mul_pos hα (show 0 < 1-α by linarith)]
    · nlinarith only [mul_pos hα (show 0 < α-1 by rcases lt_or_gt_of_ne hne with h' | h' <;> linarith)]
  let D := Icc (1/4 : ℝ) 4
  have hpos {x : ℝ} (hx : x ∈ D) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  let curv := fun x : ℝ => σ*α*(α-1)*x^(α-2)
  have hcont : ContinuousOn curv D := by
    intro x hx
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl (hpos hx).ne'))).continuousWithinAt
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show D.Nonempty from ⟨1,by constructor <;> norm_num⟩) hcont
  let K := curv m/2
  have hK : 0 < K := half_pos (mul_pos hσ (Real.rpow_pos_of_pos (hpos hm) _))
  let F := fun x : ℝ => σ*x^α-K*x^2
  let G := fun x : ℝ => σ*α*x^(α-1)-(2*K)*x
  have hF : ConvexOn ℝ D F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f':=G) (f'':=fun x => curv x-2*K) (convex_Icc ..)
    · dsimp only [F]; fun_prop (disch := positivity)
    · intro x hx
      have hx₀ := (hpos (interior_subset hx)).ne'
      have ha := (Real.hasDerivAt_rpow_const (p:=α) (Or.inl hx₀)).const_mul σ
      have hb := ((hasDerivAt_pow 2 x).const_mul K)
      have hh : HasDerivAt F (σ*(α*x^(α-1))-K*((2:ℕ)*x^(2-1:ℕ))) x := ha.sub hb
      have he : G x = σ*(α*x^(α-1))-K*((2:ℕ)*x^(2-1:ℕ)) := by simp [G]; ring
      rw [he]; exact hh.hasDerivWithinAt
    · intro x hx
      have hx₀ := (hpos (interior_subset hx)).ne'
      have ha := (Real.hasDerivAt_rpow_const (p:=α-1) (Or.inl hx₀)).const_mul (σ*α)
      have hb := (hasDerivAt_id x).const_mul (2*K)
      have hh : HasDerivAt G ((σ*α)*((α-1)*x^(α-1-1))-(2*K)*1) x := ha.sub hb
      have he : curv x-2*K = (σ*α)*((α-1)*x^(α-1-1))-(2*K)*1 := by
        rw [show α-1-1 = α-2 by ring]; dsimp [curv]; ring
      rw [he]; exact hh.hasDerivWithinAt
    · intro x hx
      have h : curv m ≤ curv x := hmin (interior_subset hx)
      dsimp only [K]; linarith
  refine ⟨K/4, by positivity, fun t ht => ?_⟩
  have ht' : t^2 ∈ D := by
    constructor
    · nlinarith only [mul_nonneg (show 0 ≤ t-1/2 by linarith [ht.1]) (show 0 ≤ t+1/2 by linarith [ht.1])]
    · nlinarith only [mul_nonneg (show 0 ≤ 2-t by linarith [ht.2]) (show 0 ≤ 2+t by linarith [ht.1])]
  have H := hF.2 (show (1:ℝ) ∈ D by constructor <;> norm_num) ht'
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [F,smul_eq_mul,one_pow,one_rpow,mul_one] at H
  rw [show (1/2:ℝ)+1/2*t^2 = (1+t^2)/2 by ring] at H
  have ht₀ : 0 ≤ t := by linarith [ht.1]
  have hs : (t-1)^2 ≤ (t^2-1)^2 := by
    nlinarith only [mul_nonneg (sq_nonneg (t-1)) (mul_nonneg ht₀ (show 0 ≤ t+2 by linarith))]
  have hs' := mul_le_mul_of_nonneg_left hs hK.le
  by_cases h : α < 1 <;> simp only [σ,radialPenalty,h,if_true,if_false,one_rpow] at H ⊢ <;>
    nlinarith only [H,hs']

theorem coarse_radial_estimates {z : ℝ} (hz : 1 ≤ z) (hne : z ≠ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Type*} (s good bad : Finset I) (w t : I → ℝ) (n e : ℝ),
      good ⊆ s → bad ⊆ s → (∀ i ∈ s, 0 ≤ w i ∧ 0 ≤ t i) →
      (∀ i ∈ good, t i ∈ Icc (1/2:ℝ) 2) → (∀ i ∈ bad, t i ≤ 1/2 ∨ 2 ≤ t i) →
      |(∑ i ∈ s, w i)-n| ≤ e →
      |(∑ i ∈ s, w i*(t i^2)^(z/2))-n| ≤ e →
      |(∑ i ∈ s, w i*((1+t i^2)/2)^(z/2))-n| ≤ e →
      (∑ i ∈ good, w i*(t i-1)^2) ≤ c*e ∧
      (∑ i ∈ bad, w i*(1+t i^z)) ≤ c*e := by
  have hz' : z/2 ≠ 1 := by intro h; exact hne (by linarith)
  have hα : 0 < z/2 := by linarith
  obtain ⟨a,ha,hgood⟩ := radialPenalty_near hα hz'
  obtain ⟨b,hb,hbad⟩ := radialPenalty_bad hz hne
  let m := min a b
  have hm : 0 < m := lt_min ha hb
  refine ⟨2/m, by positivity, ?_⟩
  intro I s good bad w t n e hgs hbs hw hg hb' hmass hanchor hshift
  let P := fun i => radialPenalty (z/2) 1 (t i^2)
  have P₀ (i : I) : 0 ≤ P i := by
    by_cases he : 1 = t i^2
    · simp [P, ← he,radialPenalty,show ((1:ℝ)+1)/2=1 by norm_num]
    · exact (radialPenalty_pos hα hz' zero_le_one (sq_nonneg _) he).le
  have budget := radialPenalty_budget s w (fun i => t i^2) hmass hanchor hshift
  have sumBound (u : Finset I) (hu : u ⊆ s) (f : I → ℝ)
      (hf : ∀ i ∈ u, m*f i ≤ P i) : (∑ i ∈ u, w i*f i) ≤ (2/m)*e := by
    have H : m*(∑ i ∈ u, w i*f i) ≤ 2*e := by
      rw [Finset.mul_sum]
      apply le_trans _ budget
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hu
        (fun i hi _ => mul_nonneg (hw i hi).1 (P₀ i)))
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hf i hi) (hw i (hu hi)).1
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith only [H]
  constructor
  · apply sumBound good hgs
    intro i hi
    exact (mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg _)).trans (hgood _ (hg i hi))
  · apply sumBound bad hbs
    intro i hi
    have ht := (hw i (hbs hi)).2
    exact (mul_le_mul_of_nonneg_right (min_le_right a b)
      (add_nonneg zero_le_one (Real.rpow_nonneg ht _))).trans (hbad _ ht (hb' i hi))

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem cubeSign_sq (b : Bool) : cubeSign b ^ 2 = 1 := by
  cases b <;> norm_num [cubeSign]

theorem pattern_card (r : ℕ) : Fintype.card (PatternIndex r) = 2 ^ r := by
  simp [PatternIndex]

theorem cubeRep_normSq (r : ℕ) (s : PatternIndex r) : normSq (cubeRep r s) = 1 := by
  have hN : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  have hNne : ((r + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hN
  have hsqrt : (Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ 2 = (r + 1 : ℕ) :=
    Real.sq_sqrt (le_of_lt hN)
  have hentry (i : Fin (r + 1)) : (cubeRep r s i) ^ 2 = 1 / (r + 1 : ℕ) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [cubeRep, Fin.cases_zero, div_pow, one_pow, hsqrt]
    · simp only [cubeRep, Fin.cases_succ, div_pow, cubeSign_sq, hsqrt]
  unfold normSq dot
  simp_rw [← pow_two, hentry]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    using mul_inv_cancel₀ hNne

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset

abbrev GridFamily (D d : ℕ) := Bool ⊕ (Fin D ⊕ Fin d)
abbrev GridChoices (B q D d : ℕ) : GridFamily D d → Type
  | .inl false => Fin B
  | .inl true => Fin q
  | .inr _ => Bool

instance (B q D d : ℕ) (l : GridFamily D d) : Fintype (GridChoices B q D d l) := by
  cases l with
  | inl b => cases b <;> exact inferInstanceAs (Fintype (Fin _))
  | inr _ => exact inferInstanceAs (Fintype Bool)
instance (B q D d : ℕ) [NeZero B] [NeZero q] (l : GridFamily D d) :
    Nonempty (GridChoices B q D d l) := by
  cases l with
  | inl b => cases b
             · exact ⟨(0 : Fin B)⟩
             · exact ⟨(0 : Fin q)⟩
  | inr _ => exact ⟨false⟩

def spike {I : Type*} [DecidableEq I] (i : I) (t : ℝ) (j : I) := if j=i then t else 0

theorem dot_spike_right {I : Type*} [Fintype I] [DecidableEq I]
    (y : I → ℝ) (i : I) (t : ℝ) : dot y (spike i t) = y i*t := by
  simp [dot,spike,mul_ite]
theorem spike_norm_sq {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (t : ℝ) : dot (spike i t) (spike i t) = t^2 := by
  rw [dot_spike_right]; simp [spike,pow_two]

def gridSigns {d : ℕ} (x : Fin d → Bool) (r : ℝ) (i : Fin d) :=
  r * cubeSign (x i) / Real.sqrt d

theorem gridSigns_norm_sq {d : ℕ} [NeZero d] (x : Fin d → Bool) (r : ℝ) :
    dot (gridSigns x r) (gridSigns x r) = r^2 := by
  have h : ∀ i, gridSigns x r i * gridSigns x r i = r^2/(d:ℝ) := by
    intro i
    dsimp only [gridSigns]
    rw [← sq, div_pow, mul_pow, cubeSign_sq, Real.sq_sqrt (Nat.cast_nonneg d), mul_one]
  simp only [dot,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [NeZero.ne d]

variable {B q D d : ℕ} {E : Type*}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D d : ℕ} {E : Type*} [Fintype E]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u v

namespace WeightedPointSet

variable {X : Type u} {I : Type v} [Fintype I]

theorem sum_over_superset (Q : WeightedPointSet X) (s : Finset X)
    (h : Q.support ⊆ s) (f : X → ℝ) :
    Q.sum f = ∑ x ∈ s, Q.weight x * f x := by
  unfold sum
  apply Finset.sum_subset h
  intro x _ hx
  rw [(Q.weight_eq_zero x).2 hx, zero_mul]

def indexedSites (p : I → X) : Finset X := Finset.univ.image p

@[simp] theorem mem_indexedSites (p : I → X) (x : X) :
    x ∈ indexedSites p ↔ ∃ i, p i = x := by simp [indexedSites]

theorem indexedSites_card (p : I → X) (hp : Function.Injective p) :
    (indexedSites p).card = Fintype.card I := by
  exact (Finset.card_image_of_injective _ hp).trans Finset.card_univ

theorem ofIndexed_sum (p : I → X) (hp : Function.Injective p) (f : X → ℝ) :
    (ofFinset (indexedSites p)).sum f = ∑ i, f (p i) := by
  rw [ofFinset_sum, indexedSites]
  exact Finset.sum_image (fun i _ j _ hij => hp hij)

end WeightedPointSet

variable {I : Type u} [Fintype I]

def toCoordinates (x : I → ℝ) : Euclidean (Fintype.card I) :=
  fun i => x ((Fintype.equivFin I).symm i)

@[simp] theorem dot_toCoordinates (x y : I → ℝ) :
    dot (toCoordinates x) (toCoordinates y) = dot x y := by
  exact (Fintype.equivFin I).symm.sum_comp (fun i => x i * y i)

@[simp] theorem normSq_toCoordinates (x : I → ℝ) :
    normSq (toCoordinates x) = normSq x := dot_toCoordinates x x

@[simp] theorem squaredDistance_toCoordinates (x y : I → ℝ) :
    squaredDistance (toCoordinates x) (toCoordinates y) = squaredDistance x y := by
  exact (Fintype.equivFin I).symm.sum_comp (fun i => (x i - y i) ^ 2)

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem normSq_eq_zero_iff {d : ℕ} (x : Euclidean d) : normSq x = 0 ↔ x = 0 := by
  simpa only [squaredDistance_eq_normSq_sub, sub_zero] using squaredDistance_eq_zero_iff x 0

def orthogonalityMap {I : Type*} [Fintype I] {d : ℕ} (v : I → Euclidean d) :
    Euclidean d →ₗ[ℝ] (I → ℝ) where
  toFun := fun e i => dot e (v i)
  map_add' := by
    intro x y
    funext i
    exact dot_add_left x y (v i)
  map_smul' := by
    intro c x
    funext i
    exact dot_smul_left c x (v i)

theorem exists_unit_orthogonal {I : Type*} [Fintype I] {d : ℕ}
    (v : I → Euclidean d) (hcard : Fintype.card I < d) :
    ∃ e : Euclidean d, normSq e = 1 ∧ ∀ i, dot e (v i) = 0 := by
  let L := orthogonalityMap v
  have hdim : Module.finrank ℝ (I → ℝ) < Module.finrank ℝ (Euclidean d) := by
    simpa only [Euclidean, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hcard
  have hker : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hn : 0 < normSq x := lt_of_le_of_ne (normSq_nonneg x)
    (Ne.symm (fun h => hx₀ ((normSq_eq_zero_iff x).mp h)))
  have hs : 0 < Real.sqrt (normSq x) := Real.sqrt_pos.mpr hn
  refine ⟨(1 / Real.sqrt (normSq x)) • x, ?_, ?_⟩
  · rw [normSq_smul, one_div_pow, Real.sq_sqrt (le_of_lt hn)]
    field_simp
  · intro i
    rw [dot_smul_left]
    have hz : L x = 0 := hx
    have hi := congrFun hz i
    change dot x (v i) = 0 at hi
    rw [hi, mul_zero]

theorem reserve_height_prescription {d : ℕ} (e c₀ : Euclidean d) (K : ℝ)
    (he : normSq e = 1) (hc : dot c₀ e = 0) (hK : normSq c₀ ≤ K) :
    ∃ c : Euclidean d, normSq c = K ∧
      ∀ p : Euclidean d, dot p e = 0 →
        squaredDistance p c = squaredDistance p c₀ + K - normSq c₀ := by
  let s := Real.sqrt (K - normSq c₀)
  have hs : s ^ 2 = K - normSq c₀ := Real.sq_sqrt (sub_nonneg.mpr hK)
  refine ⟨c₀ + s • e, ?_, ?_⟩
  · rw [normSq_add, normSq_smul, dot_smul_right, he, hc]
    nlinarith
  · intro p hp
    rw [squaredDistance_eq, squaredDistance_eq, normSq_add, normSq_smul,
      dot_add_right, dot_smul_right, dot_smul_right, he, hc, hp]
    nlinarith

def fromCoordinates {V : Type*} [Fintype V] (x : Euclidean (Fintype.card V)) : V → ℝ :=
  fun i => x (Fintype.equivFin V i)

theorem toCoordinates_fromCoordinates {V : Type*} [Fintype V]
    (x : Euclidean (Fintype.card V)) : toCoordinates (fromCoordinates (V := V) x) = x := by
  funext i
  simp only [toCoordinates, fromCoordinates, Equiv.apply_symm_apply]

theorem dot_toCoordinates_left {V : Type*} [Fintype V] (x : V → ℝ)
    (y : Euclidean (Fintype.card V)) :
    dot (toCoordinates x) y = dot x (fromCoordinates (V := V) y) := by
  calc
    dot (toCoordinates x) y = dot (toCoordinates x)
        (toCoordinates (fromCoordinates (V := V) y)) :=
      congrArg (fun w => dot (toCoordinates x) w) (toCoordinates_fromCoordinates y).symm
    _ = _ := dot_toCoordinates _ _

end CapacitatedCoresets
end
end

section
noncomputable section

namespace CapacitatedCoresets

def logScale (k : ℕ) (ε : ℝ) : ℝ := 1 + Real.log ((k : ℝ) / ε)

def logLower (c : ℝ) (p k : ℕ) (ε rate : ℝ) : ℝ := c * rate / logScale k ε ^ p

def unconstrainedRate (z : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  (k : ℝ) * ε ^ (-2 : ℝ) * min (ε ^ (-z)) ((k : ℝ) ^ (z / (z + 2)))

def coarseRate (z : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  (k : ℝ) * min (k : ℝ) (ε ^ (-(z + 2)))

theorem logScale_pos (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    0 < logScale k ε := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hratio : (1 : ℝ) ≤ (k : ℝ) / ε := (le_div_iff₀ hε₀).2 (by linarith)
  have hlog := Real.log_nonneg hratio
  unfold logScale
  linarith

def MultisetUnconstrainedHardInstance (k : ℕ) (z ε bound : ℝ) : Prop :=
  ∃ d : ℕ, ∃ P : WeightedPointSet (Euclidean d), P.IsIntegral ∧
    ∀ Q : WeightedPointSet (Euclidean d),
      IsUnconstrainedCoreset P Q k z ε → bound ≤ (Q.supportSize : ℝ)

def Theorem11_1Statement : Prop :=
  ∀ z : ℝ, 1 ≤ z → ∃ c : ℝ, 0 < c ∧ ∃ p : ℕ,
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
      DistinctUnconstrainedHardInstance k z ε (logLower c p k ε (unconstrainedRate z k ε))

def Theorem11_1MultisetStatement : Prop :=
  ∀ z : ℝ, 1 ≤ z → ∃ c : ℝ, 0 < c ∧ ∃ p : ℕ,
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
      MultisetUnconstrainedHardInstance k z ε (logLower c p k ε (unconstrainedRate z k ε))

def Lemma11_5Statement : Prop :=
  ∀ z : ℝ, 1 ≤ z → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      DistinctUnconstrainedHardInstance k z ε (c * coarseRate z k ε) ∧
      DistinctUnconstrainedHardInstance k z ε (c * baselineRate k ε)

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {A C I J T : Type*}
variable [Fintype A] [Fintype C] [Fintype I] [Fintype J] [Fintype T]

structure RepresentativeAllocation (Q : WeightedPointSet X) (A C : Type*) where
  sites : A → C → Finset X
  subset_support : ∀ a c, sites a c ⊆ Q.support
  disjoint : ∀ p q : A × C, p ≠ q →
    Disjoint (sites p.1 p.2) (sites q.1 q.2)

namespace RepresentativeAllocation

end RepresentativeAllocation

theorem count_cells_from_error (m : C → ℕ) (e : C → ℝ) (m₀ : ℕ) (ρ : ℝ)
    (hρ : 0 < ρ) (he : ∀ c, 0 ≤ e c)
    (hhard : ∀ c, m c ≤ m₀ → ρ ≤ e c)
    (hbudget : ∑ c, e c ≤ (Fintype.card C : ℝ) * ρ / 2) :
    (Fintype.card C : ℝ) * m₀ / 2 ≤ ∑ c, (m c : ℝ) := by
  let light := Finset.univ.filter (fun c => m c ≤ m₀)
  let heavy := Finset.univ.filter (fun c => ¬ m c ≤ m₀)
  have hlower : (light.card : ℝ) * ρ ≤ ∑ c, e c := by
    calc
      (light.card : ℝ) * ρ = ∑ _c ∈ light, ρ := by simp
      _ ≤ ∑ c ∈ light, e c := Finset.sum_le_sum fun c hc =>
        hhard c (Finset.mem_filter.mp hc).2
      _ ≤ ∑ c, e c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ light)
        (fun c _ _ => he c)
  have hlight : (light.card : ℝ) ≤ (Fintype.card C : ℝ) / 2 := by nlinarith
  have hpartition := card_filter_partition (fun c => m c ≤ m₀)
  change (light.card : ℝ) + (heavy.card : ℝ) = _ at hpartition
  have hheavy : (Fintype.card C : ℝ) / 2 ≤ (heavy.card : ℝ) := by linarith
  have hcount : (heavy.card : ℝ) * m₀ ≤ ∑ c, (m c : ℝ) := by
    calc
      (heavy.card : ℝ) * m₀ = ∑ _c ∈ heavy, (m₀ : ℝ) := by simp
      _ ≤ ∑ c ∈ heavy, (m c : ℝ) := by
        apply Finset.sum_le_sum
        intro c hc
        have hm : m₀ ≤ m c := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hc).2)
        exact_mod_cast hm
      _ ≤ ∑ c, (m c : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ heavy)
        (fun c _ _ => Nat.cast_nonneg _)
  have hm₀ : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  nlinarith

end CapacitatedCoresets
end
end

section
namespace CapacitatedCoresets

theorem paired_query_error (p₀ p₁ q₀ q₁ ε : ℝ)
    (h₀ : |q₀ - p₀| ≤ ε * p₀) (h₁ : |q₁ - p₁| ≤ ε * p₁) :
    |(q₀ - q₁) - (p₀ - p₁)| ≤ ε * (p₀ + p₁) := by
  have heq : (q₀ - q₁) - (p₀ - p₁) = (q₀ - p₀) + -(q₁ - p₁) := by ring
  rw [heq]
  calc
    |q₀ - p₀ + -(q₁ - p₁)| ≤ |q₀ - p₀| + |-(q₁ - p₁)| := abs_add_le _ _
    _ ≤ ε * p₀ + ε * p₁ := by rw [abs_neg]; exact add_le_add h₀ h₁
    _ = ε * (p₀ + p₁) := by ring

end CapacitatedCoresets
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {A I J T : Type*}
variable [Fintype A] [Fintype I] [Fintype J] [Fintype T]

theorem average_midpoint_error (g h S : T → ℝ) :
    average (fun t => |(g t + h t) / 2 - S t|) ≤
      (average (fun t => |g t - S t|) + average (fun t => |h t - S t|)) / 2 := by
  have hp (t : T) : |(g t + h t) / 2 - S t| ≤ (|g t - S t| + |h t - S t|) / 2 := by
    calc
      |(g t + h t) / 2 - S t| = |((g t - S t) + (h t - S t)) / 2| := by
        congr 1
        ring
      _ = |(g t - S t) + (h t - S t)| / 2 := by rw [abs_div]; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  unfold average
  have hs := Finset.sum_le_sum (fun t (_ : t ∈ (Finset.univ : Finset T)) => hp t)
  have hd := div_le_div_of_nonneg_right hs (show (0 : ℝ) ≤ Fintype.card T by positivity)
  simpa [Finset.sum_div, Finset.sum_add_distrib, add_div, div_div, mul_comm] using hd

theorem normSq_neg {d : ℕ} (v : Euclidean d) : normSq (-v) = normSq v := by
  simp [normSq, dot]

theorem selected_to_even_error_sum {r : ℕ} [Nonempty T]
    (g : I → J → Euclidean r → ℝ) (S : Euclidean r → ℝ)
    (hS : ∀ v, S (-v) = S v)
    (direction : T → Euclidean r) (hunit : ∀ t, normSq (direction t) = 1) (δ : ℝ)
    (hmeasure : ∀ v : I → Euclidean r, (∀ i, normSq (v i) = 1) →
      ∀ s : I → Finset J, |∑ i, ∑ j ∈ s i, (g i j (v i) - S (v i))| ≤ δ) :
    (∑ i, ∑ j, average (fun t =>
      |(g i j (direction t) + g i j (-direction t)) / 2 - S (direction t)|)) ≤ 2 * δ := by
  have hplus : (∑ i, ∑ j, average (fun t => |g i j (direction t) - S (direction t)|)) ≤
      2 * δ := by
    apply sum_cell_average_le
    intro θ s
    exact hmeasure (fun i => direction (θ i)) (fun i => hunit (θ i)) s
  have hminus : (∑ i, ∑ j, average (fun t => |g i j (-direction t) - S (direction t)|)) ≤
      2 * δ := by
    apply sum_cell_average_le
    intro θ s
    simpa only [hS] using
      hmeasure (fun i => -direction (θ i)) (fun i => by rw [normSq_neg]; exact hunit (θ i)) s
  have hmid : (∑ i, ∑ j, average (fun t =>
      |(g i j (direction t) + g i j (-direction t)) / 2 - S (direction t)|)) ≤
      ((∑ i, ∑ j, average (fun t => |g i j (direction t) - S (direction t)|)) +
       (∑ i, ∑ j, average (fun t => |g i j (-direction t) - S (direction t)|))) / 2 := by
    calc
      _ ≤ ∑ i, ∑ j,
          (average (fun t => |g i j (direction t) - S (direction t)|) +
            average (fun t => |g i j (-direction t) - S (direction t)|)) / 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact Finset.sum_le_sum fun j _ => average_midpoint_error _ _ _
      _ = _ := by simp [add_div, Finset.sum_div, Finset.sum_add_distrib]
  linarith

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators

namespace CapacitatedCoresets
open Finset

end CapacitatedCoresets

namespace CapacitatedCoresets
open Finset

theorem weighted_sum_congr {X : Type*} (P : WeightedPointSet X) {f g : X → ℝ}
    (h : ∀ x ∈ P.support, f x = g x) : P.sum f = P.sum g := by
  apply sum_congr rfl
  intro x hx
  rw [h x hx]

end CapacitatedCoresets

namespace CapacitatedCoresets
open Finset

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset

end CapacitatedCoresets

namespace CapacitatedCoresets
open Finset

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Finset Real Set

private theorem nearest_square_min {d m : ℕ} [Nonempty (Fin m)]
    (A : Fin m → Euclidean d) (x : Euclidean d) :
    nearestDistance A x ^ 2 = finiteMin (fun j => squaredDistance x (A j)) := by
  have hs (j : Fin m) : euclideanDistance x (A j)^2 = squaredDistance x (A j) :=
    Real.sq_sqrt (squaredDistance_nonneg _ _)
  obtain ⟨j,hj⟩ := nearestDistance_attained A x
  apply le_antisymm (le_finiteMin _ _ (fun i => (pow_le_pow_left₀ (nearestDistance_nonneg A x)
    (nearestDistance_le A x i) 2).trans_eq (hs i)))
  rw [← hj, hs]
  exact finiteMin_le _ _

theorem nearest_square_shift {d m : ℕ} [Nonempty (Fin m)]
    (A : Fin m → Euclidean d) (x v : Euclidean d)
    (hx : dot x v = 0) (ha : ∀ j, dot (A j) v = 0) :
    nearestDistance (fun j => A j + v) x ^ 2 = nearestDistance A x ^ 2 + normSq v := by
  have h (j : Fin m) : squaredDistance x (A j+v) = squaredDistance x (A j)+normSq v := by
    simp only [squaredDistance_eq,normSq_add,dot_add_right,ha,hx]; ring
  rw [nearest_square_min, nearest_square_min]; simp_rw [h]
  obtain ⟨i,hi⟩ := finiteMin_attained (fun j => squaredDistance x (A j))
  apply le_antisymm ((finiteMin_le _ i).trans_eq (congrArg (· + normSq v) hi))
  exact le_finiteMin _ _ (fun j => add_le_add_left (finiteMin_le _ j) _)

theorem coreset_anchor_radial {z : ℝ} (hz : 1 ≤ z) (hne : z ≠ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ {d m k : ℕ} [Nonempty (Fin m)]
      (P Q : WeightedPointSet (Euclidean d)) (A : Fin m → Euclidean d)
      (u : Euclidean d) (s ε : ℝ), 0 < s → normSq u = 1 → m ≤ k →
      IsUnconstrainedCoreset P Q k z ε →
      (∀ x ∈ P.support, nearestDistance A x = s ∧ dot x u = 0) →
      (∀ x ∈ Q.support, dot x u = 0) → (∀ i, dot (A i) u = 0) →
      ∀ good bad : Finset (Euclidean d), good ⊆ Q.support → bad ⊆ Q.support →
      (∀ x ∈ good, nearestDistance A x/s ∈ Icc (1/2:ℝ) 2) →
      (∀ x ∈ bad, nearestDistance A x/s ≤ 1/2 ∨ 2 ≤ nearestDistance A x/s) →
      (∑ x ∈ good, Q.weight x*(nearestDistance A x/s-1)^2) ≤ c*(ε*P.mass) ∧
      (∑ x ∈ bad, Q.weight x*(1+(nearestDistance A x/s)^z)) ≤ c*(ε*P.mass) := by
  obtain ⟨c,hc,H⟩ := coarse_radial_estimates hz hne
  refine ⟨c,hc,?_⟩
  intro d m k hm P Q A u s ε hs hu hmk hcore hP hQ hA good bad hg hb hgood hbad
  let t := fun x => nearestDistance A x/s
  let α := z/2
  have hm' : 0 < m := Fin.pos_iff_nonempty.mpr hm
  have hz₀ : 0 ≤ z := by linarith
  let v := s • u
  have hv : normSq v = s^2 := by simp [v,normSq_smul,hu]
  let B := fun i => A i + v
  have t₀ (x) : 0 ≤ t x := div_nonneg (nearestDistance_nonneg A x) hs.le
  have hsq (x : Euclidean d) (hx : dot x u = 0) :
      nearestDistance B x^2 = s^2*(1+t x^2) := by
    rw [show nearestDistance B x^2 = _ from nearest_square_shift A x v
      (by simp [v,dot_smul_right,hx]) (fun i => by simp [v,dot_smul_right,hA]),hv]
    dsimp [t]; field_simp; ring
  have hpow (a : ℝ) (ha : 0 ≤ a) : (a^2)^α = a^z := by
    rw [← Real.rpow_natCast_mul ha]; congr 1; dsimp [α]; ring
  have hAeq (x : Euclidean d) : nearestDistance A x^z = s^z*(t x^2)^α := by
    rw [hpow _ (t₀ _), ← Real.mul_rpow hs.le (t₀ _)]
    congr 1; dsimp [t]; field_simp
  let b := (s^2*2)^α
  have bpos : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have hBeq (x : Euclidean d) (hx : dot x u = 0) :
      nearestDistance B x^z = b*((1+t x^2)/2)^α := by
    rw [← hpow _ (nearestDistance_nonneg B x),hsq x hx]
    dsimp only [b]; rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  have test (C : Fin m → Euclidean d) (g : Euclidean d → ℝ) (a : ℝ) (ha : 0 < a)
      (hp : ∀ x ∈ P.support, nearestDistance C x^z = a)
      (hq : ∀ x ∈ Q.support, nearestDistance C x^z = a*g x) :
      |Q.sum g - P.mass| ≤ ε*P.mass := by
    have h := hcore m hm' hmk C
    rw [unconstrainedCost_eq_nearest _ _ hz₀, unconstrainedCost_eq_nearest _ _ hz₀,
      weighted_sum_congr Q hq, WeightedPointSet.sum_const_mul,
      weighted_sum_congr P hp, WeightedPointSet.sum_const, mul_comm P.mass a,
      ← mul_sub,abs_mul,abs_of_pos ha, mul_left_comm ε a] at h
    exact (mul_le_mul_iff_right₀ ha).mp h
  apply H Q.support good bad Q.weight t P.mass (ε*P.mass) hg hb
    (fun x _ => ⟨Q.nonneg x,t₀ x⟩) hgood hbad
  · simpa [WeightedPointSet.mass,WeightedPointSet.sum] using
      unconstrained_mass_error P Q u hu (by omega) hz₀ hcore
  · exact test A _ _ (Real.rpow_pos_of_pos hs _)
      (fun x hx => by rw [(hP x hx).1]) (fun x _ => hAeq x)
  · apply test B _ b bpos _ (fun x hx => hBeq x (hQ x hx))
    intro x hx
    rw [hBeq x (hP x hx).2]
    simp [t,(hP x hx).1,hs.ne',show ((1:ℝ)+1)/2=1 by norm_num]

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
open Finset
namespace CapacitatedCoresets

private def affineSignSum {r : ℕ} (a : ℝ) (v : Fin r → ℝ) (u : PatternIndex r) :=
  a + ∑ i, cubeSign (u i) * v i

private theorem average_cons (r : ℕ) (f : PatternIndex (r+1) → ℝ) :
    average f = (average (fun u => f (Fin.cons false u)) +
      average (fun u => f (Fin.cons true u))) / 2 := by
  unfold average
  rw [← (Fin.consEquiv (fun _ : Fin (r+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [pattern_card, Nat.cast_pow, Nat.cast_ofNat]
  change ((∑ u, f (Fin.cons true u)) + ∑ u, f (Fin.cons false u)) / (2:ℝ)^(r+1) = _
  rw [pow_succ]
  field_simp
  <;> ring

private theorem affineSignSum_cons {r : ℕ} (a : ℝ) (v : Fin (r+1) → ℝ)
    (b : Bool) (u : PatternIndex r) :
    affineSignSum a v (Fin.cons b u) = affineSignSum (a + cubeSign b * v 0) (fun i => v i.succ) u := by
  unfold affineSignSum
  rw [Fin.sum_univ_succ]
  simp [add_assoc]

theorem sign_sum_second_moment (r : ℕ) (a : ℝ) (v : Fin r → ℝ) :
    average (fun u => (affineSignSum a v u)^2) = a^2 + normSq v := by
  induction r generalizing a with
  | zero => simp [affineSignSum, normSq, dot]
  | succ r ih =>
    rw [average_cons]
    simp_rw [affineSignSum_cons]
    rw [ih, ih]
    simp only [normSq, dot, Fin.sum_univ_succ (n := r) (fun i => v i * v i)]
    norm_num [cubeSign]
    <;> ring

theorem sign_sum_fourth_moment (r : ℕ) (a : ℝ) (v : Fin r → ℝ) :
    average (fun u => (affineSignSum a v u)^4) ≤
      a^4 + 6*a^2*normSq v + 3*(normSq v)^2 := by
  induction r generalizing a with
  | zero => simp [affineSignSum, normSq, dot]
  | succ r ih =>
    rw [average_cons]
    simp_rw [affineSignSum_cons]
    have h₁ := ih (a + cubeSign false * v 0) (fun i => v i.succ)
    have h₂ := ih (a + cubeSign true * v 0) (fun i => v i.succ)
    have hs : normSq v = (v 0)^2 + normSq (fun i : Fin r => v i.succ) := by
      simp only [normSq, dot, Fin.sum_univ_succ (n := r) (fun i => v i*v i), pow_two]
    rw [hs]
    norm_num [cubeSign] at h₁ h₂ ⊢
    nlinarith only [h₁, h₂, sq_nonneg ((v 0)^2)]

private theorem cubeRep_dot_affine {r : ℕ} (u : PatternIndex r) (y : Euclidean (r+1)) :
    dot (cubeRep r u) y = affineSignSum (y 0) (fun i => y i.succ) u / Real.sqrt ((r+1:ℕ):ℝ) := by
  unfold dot cubeRep affineSignSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, ← add_div]
  ring

private theorem average_scale {ι : Type*} [Fintype ι] (a : ℝ) (f : ι → ℝ) :
    average (fun i => a*f i) = a * average f := by
  unfold average
  rw [← Finset.mul_sum]
  ring

theorem mean_abs_of_moments {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (V : ℝ)
    (hV : 0 ≤ V) (h₂ : average (fun i => f i ^ 2) = V)
    (h₄ : average (fun i => f i ^ 4) ≤ 3 * V^2) :
    Real.sqrt V / Real.sqrt 3 ≤ average (fun i => |f i|) ∧
    average (fun i => |f i|) ≤ Real.sqrt V := by
  let E := average (fun i => |f i|)
  have hE : 0 ≤ E := average_nonneg fun i => abs_nonneg _
  have hmean : E^2 ≤ V := by
    have hv := average_nonneg (f := fun i => (|f i| - E)^2) (fun i => sq_nonneg _)
    have hpoint (i : ι) : (|f i| - E)^2 = f i^2 + ((-2*E)*|f i| + E^2) := by
      nlinarith only [sq_abs (f i)]
    simp_rw [hpoint] at hv
    rw [average_add, average_add, average_scale, average_const, h₂] at hv
    change 0 ≤ V + (-2*E*E + E^2) at hv
    linarith
  refine ⟨?_, (Real.le_sqrt hE hV).2 hmean⟩
  by_cases hz : V = 0
  · simpa [hz] using hE
  have hvpos := lt_of_le_of_ne hV (Ne.symm hz)
  let s := Real.sqrt V
  let c := Real.sqrt 3 * s
  have hs : 0 < s := Real.sqrt_pos.2 hvpos
  have hc : 0 < c := mul_pos (Real.sqrt_pos.2 (by norm_num)) hs
  have hs₂ : s ^2 = V := Real.sq_sqrt hV
  have hthree : Real.sqrt 3 ^2 = 3 := Real.sq_sqrt (by norm_num)
  have hc₂ : c^2 = 3*V := by simp only [c, mul_pow, hthree, hs₂]
  have hp (i : ι) : 0 ≤ f i^4 + ((-3*c^2)*f i^2 + 2*c^3*|f i|) := by
    have := mul_nonneg (mul_nonneg (abs_nonneg (f i)) (sq_nonneg (|f i|-c)))
      (show 0 ≤ |f i|+2*c by positivity)
    have h := sq_abs (f i)
    have h' := congrArg (fun t : ℝ => t^2) h
    nlinarith only [this, h, h', congrArg (fun t:ℝ => t*c^2) h]
  have ha := average_nonneg hp
  rw [average_add, average_add, average_scale, average_scale, h₂] at ha
  change 0 ≤ average (fun i => f i^4) + (-3*c^2*V + 2*c^3*E) at ha
  have hlow : V ≤ c*E := by
    apply le_of_mul_le_mul_left (a := 6*V) _ (by positivity)
    nlinarith only [ha, h₄, congrArg (fun x : ℝ => x*V) hc₂,
      congrArg (fun x:ℝ => x*c*E) hc₂]
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
  apply le_of_mul_le_mul_left (a := s) _ hs
  dsimp only [c] at hlow
  nlinarith only [hlow, hs₂]

theorem average_abs_projection_bounds (r : ℕ) (y : Euclidean (r+1)) :
    Real.sqrt (normSq y) / (Real.sqrt 3 * Real.sqrt ((r+1:ℕ):ℝ)) ≤
      average (fun u => absProjection (cubeRep r u) y) ∧
    average (fun u => absProjection (cubeRep r u) y) ≤
      Real.sqrt (normSq y) / Real.sqrt ((r+1:ℕ):ℝ) := by
  let a := y 0
  let v (i : Fin r) := y i.succ
  have hV : normSq y = a^2 + normSq v := by
    unfold normSq dot
    rw [Fin.sum_univ_succ]
    simp [a,v,pow_two]
  have h₂ := sign_sum_second_moment r a v
  rw [← hV] at h₂
  have h₄ := sign_sum_fourth_moment r a v
  have h₄' : average (fun u => affineSignSum a v u ^4) ≤ 3*(normSq y)^2 := by
    rw [hV]
    nlinarith only [h₄, sq_nonneg (a^2)]
  have hm := mean_abs_of_moments _ _ (normSq_nonneg y) h₂ h₄'
  let d := Real.sqrt ((r+1:ℕ):ℝ)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hup (u : PatternIndex r) : absProjection (cubeRep r u) y = d⁻¹ * |affineSignSum a v u| := by
    rw [absProjection, cubeRep_dot_affine, abs_div, abs_of_pos hd]; ring
  simp_rw [hup]
  rw [average_scale]
  change Real.sqrt (normSq y) / (Real.sqrt 3 * d) ≤ _ ∧ _ ≤ Real.sqrt (normSq y) / d
  constructor
  · calc
      _ = (Real.sqrt (normSq y)/Real.sqrt 3) / d := by ring
      _ ≤ _ := by simpa only [div_eq_inv_mul] using div_le_div_of_nonneg_right hm.1 hd.le
  · simpa only [div_eq_inv_mul] using (div_le_div_of_nonneg_right hm.2 hd.le)

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Real Set

theorem cell_power_lipschitz (p : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ Icc (1/2 : ℝ) 9, ∀ y ∈ Icc (1/2 : ℝ) 9,
      |x^p-y^p| ≤ L * |x-y| := by
  let B := max ((1/2:ℝ)^(p-1)) ((9:ℝ)^(p-1))
  have hB : 0 ≤ B := (Real.rpow_nonneg (by norm_num : 0 ≤ (9:ℝ)) _).trans (le_max_right _ _)
  refine ⟨1+|p| *B, by positivity, ?_⟩
  intro x hx y hy
  have hd (u : ℝ) (hu : u ∈ Icc (1/2:ℝ) 9) : HasDerivAt (fun t : ℝ => t^p) (p*u^(p-1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) hu.1)))
  have hb (u : ℝ) (hu : u ∈ Icc (1/2:ℝ) 9) : u^(p-1) ≤ B := by
    rcases le_total 0 (p-1) with h | h
    · exact (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 h).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1 h).trans (le_max_left _ _)
  have hder (u : ℝ) (hu : u ∈ Icc (1/2:ℝ) 9) :
      ‖deriv (fun t : ℝ => t^p) u‖ ≤ 1+|p| *B := by
    rw [(hd u hu).deriv, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)]
    linarith [mul_le_mul_of_nonneg_left (hb u hu) (abs_nonneg p)]
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).differentiableAt) hder (convex_Icc (1/2 : ℝ) 9) hy hx

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem cellTarget_even (r : ℕ) (α ell δ A : ℝ) (w : PatternIndex r → ℚ)
    (v : Euclidean (r + 1)) : cellTarget r α ell δ A w (-v) = cellTarget r α ell δ A w v := by
  simp [cellTarget, absProjection, dot_neg_right]

def Lemma11_3GeneralStatement : Prop :=
  ∀ z : ℝ, 1 ≤ z → ∃ c₀ κ C ell₀ : ℝ,
    0 < c₀ ∧ c₀ < 1 / 64 ∧ 0 < κ ∧ 2 ≤ C ∧ 4 ≤ ell₀ ∧
    ∃ d₀ : ℕ, 8 ≤ d₀ ∧ ∀ r : ℕ, Even (r + 1) → d₀ ≤ r + 1 →
    ∀ ell δ A : ℝ, ell₀ ≤ ell → 0 < δ → δ ≤ κ / (r + 1 : ℕ) →
    2 * ell ^ 2 ≤ A → A ≤ 4 * ell ^ 2 → ∀ J : ℕ, 1 ≤ J →
    ∃ w : PatternIndex r → ℚ,
      (∀ x, 1 < (w x : ℝ) ∧ (w x : ℝ) < 2) ∧
      CellHardness r (z / 2) ell c₀ (4 * J * Fintype.card (PatternIndex r))
        (cellForcedError r (z / 2) ell δ A) (cellThreshold C J r δ)
        (cellTarget r (z / 2) ell δ A w)

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}
theorem measurement_dot_bound {V : Type*} [Fintype V] (x y : V → ℝ) {R S : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hx : normSq x ≤ R^2) (hy : normSq y ≤ S^2) :
    |dot x y| ≤ R*S := by
  have hc : (dot x y)^2 ≤ normSq x*normSq y := by
    simpa only [dot,normSq,← sq] using sum_mul_sq_le_sq_mul_sq (univ : Finset V) x y
  have h := hc.trans (mul_le_mul hx hy (normSq_nonneg y) (sq_nonneg R))
  have hr := mul_nonneg hR hS
  rw [← mul_pow] at h
  exact le_of_sq_le_sq (by simpa [sq_abs] using h) hr

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q : ℕ}

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real

theorem lemma11_3_general : Lemma11_3GeneralStatement :=
  PriceCapacities.LowerBound.lemma_11_3_general

end CapacitatedCoresets
end
end

section
noncomputable section

namespace CapacitatedCoresets

theorem logScale_ge_one (k : ℕ) (hk : 1 ≤ k) (ε : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) : 1 ≤ logScale k ε := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hratio : (1 : ℝ) ≤ (k : ℝ) / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hh := Real.log_nonneg hratio
  dsimp only [logScale]
  linarith

theorem logScale_antitone_precision (k : ℕ) (hk : 1 ≤ k) (ε ε' : ℝ)
    (hε : 0 < ε) (heps : ε ≤ ε') : logScale k ε' ≤ logScale k ε := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 1) hk)
  have hε' : 0 < ε' := hε.trans_le heps
  have hratio : (k : ℝ) / ε' ≤ (k : ℝ) / ε :=
    (div_le_div_iff₀ hε' hε).mpr (mul_le_mul_of_nonneg_left heps (le_of_lt hk'))
  have hh := Real.log_le_log (div_pos hk' hε') hratio
  dsimp only [logScale]
  linarith

theorem unconstrainedRate_nonneg (z : ℝ) (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    0 ≤ unconstrainedRate z k ε := by unfold unconstrainedRate; positivity

theorem logLower_mono_constant (k p : ℕ) (ε r c C : ℝ)
    (hlog : 0 ≤ logScale k ε) (hr : 0 ≤ r) (hc : c ≤ C) :
    logLower c p k ε r ≤ logLower C p k ε r :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hr) (pow_nonneg hlog p)

theorem unconstrainedRate_double_precision (z : ℝ) (hz : 1 ≤ z)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (2 : ℝ) ^ (-(z + 2)) * unconstrainedRate z k ε ≤ unconstrainedRate z k (2 * ε) := by
  let s := (2 : ℝ) ^ (-z)
  let E := ε ^ (-z)
  let K := (k : ℝ) ^ (z / (z + 2))
  have hs₀ : 0 ≤ s := Real.rpow_nonneg (by norm_num) _
  have hs₁ : s ≤ 1 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -z ≤ 0 by linarith)
    simpa only [s, Real.rpow_zero] using hh
  have hE : 0 ≤ E := Real.rpow_nonneg (le_of_lt hε) _
  have hK : 0 ≤ K := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hmin : s * min E K ≤ min (s * E) K := by
    apply le_min
    · exact mul_le_mul_of_nonneg_left (min_le_left E K) hs₀
    · exact (mul_le_mul_of_nonneg_left (min_le_right E K) hs₀).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs₁ hK)
  have hfac : (2 : ℝ) ^ (-(z + 2)) = (2 : ℝ) ^ (-2 : ℝ) * s := by
    dsimp only [s]
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  unfold unconstrainedRate
  rw [Real.mul_rpow (z := (-2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hε),
    Real.mul_rpow (z := -z) (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hε), hfac]
  dsimp only [s]
  have hm := mul_le_mul_of_nonneg_left hmin
    (show 0 ≤ (k : ℝ) * (2 : ℝ) ^ (-2 : ℝ) * ε ^ (-2 : ℝ) by positivity)
  dsimp only [s, E, K] at hm
  nlinarith only [hm]

theorem logLower_double_precision (z : ℝ) (hz : 1 ≤ z) (k p : ℕ) (hk : 2 ≤ k)
    (ε c : ℝ) (hε : 0 < ε) (hε₁ : ε < 1 / 4) (hc : 0 ≤ c) :
    logLower (c * (2 : ℝ) ^ (-(z + 2))) p k ε (unconstrainedRate z k ε) ≤
      logLower c p k (2 * ε) (unconstrainedRate z k (2 * ε)) := by
  have hk₁ : 1 ≤ k := by omega
  have hlog₁ := logScale_pos k hk₁ ε hε (by linarith)
  have hlog₂ := logScale_pos k hk₁ (2 * ε) (by positivity) (by linarith)
  have hlogcmp := logScale_antitone_precision k hk₁ ε (2 * ε) hε (by linarith)
  have hpow : logScale k (2 * ε) ^ p ≤ logScale k ε ^ p := by gcongr
  have hrate := unconstrainedRate_double_precision z hz k ε hε
  have hnum : (c * (2 : ℝ) ^ (-(z + 2))) * unconstrainedRate z k ε ≤
      c * unconstrainedRate z k (2 * ε) := by
    have hh := mul_le_mul_of_nonneg_left hrate hc
    nlinarith only [hh]
  unfold logLower
  calc
    (c * (2 : ℝ) ^ (-(z + 2))) * unconstrainedRate z k ε / logScale k ε ^ p ≤
        c * unconstrainedRate z k (2 * ε) / logScale k ε ^ p :=
      div_le_div_of_nonneg_right hnum (pow_nonneg (le_of_lt hlog₁) p)
    _ ≤ c * unconstrainedRate z k (2 * ε) / logScale k (2 * ε) ^ p := by
      apply (div_le_div_iff₀ (pow_pos hlog₁ p) (pow_pos hlog₂ p)).mpr
      exact mul_le_mul_of_nonneg_left hpow
        (mul_nonneg hc (unconstrainedRate_nonneg z k (2 * ε) (by positivity)))

theorem unconstrainedRate_coarse_bound (z : ℝ) (hz : 1 ≤ z) (k : ℕ)
    (ε : ℝ) (hε : 1 / 4 ≤ ε) :
    unconstrainedRate z k ε ≤ (k : ℝ) * (4 : ℝ) ^ (z + 2) := by
  have hε₀ : 0 < ε := by linarith
  have hrpow : ε ^ (-2 : ℝ) * ε ^ (-z) = ε ^ (-(z + 2)) := by
    rw [← Real.rpow_add hε₀]
    congr 1
    ring
  have hinv : (1 / 4 : ℝ) ^ (-(z + 2)) = (4 : ℝ) ^ (z + 2) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  calc
    unconstrainedRate z k ε ≤ (k : ℝ) * ε ^ (-2 : ℝ) * ε ^ (-z) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = (k : ℝ) * ε ^ (-(z + 2)) := by rw [mul_assoc, hrpow]
    _ ≤ (k : ℝ) * (1 / 4 : ℝ) ^ (-(z + 2)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hε (by linarith)) (Nat.cast_nonneg k)
    _ = _ := by rw [hinv]

theorem logLower_coarse_le_k (z : ℝ) (hz : 1 ≤ z) (k p : ℕ) (hk : 1 ≤ k)
    (ε c : ℝ) (hε : 1 / 4 ≤ ε) (hε₁ : ε ≤ 1) (hc : 0 ≤ c)
    (hcbound : c ≤ (4 : ℝ) ^ (-(z + 2))) :
    logLower c p k ε (unconstrainedRate z k ε) ≤ (k : ℝ) := by
  have hε₀ : 0 < ε := by linarith
  have hlog := logScale_ge_one k hk ε hε₀ hε₁
  have hden : 1 ≤ logScale k ε ^ p := one_le_pow₀ hlog
  have hrate := unconstrainedRate_coarse_bound z hz k ε hε
  have hnonneg := unconstrainedRate_nonneg z k ε (le_of_lt hε₀)
  have hcancel : (4 : ℝ) ^ (-(z + 2)) * ((k : ℝ) * (4 : ℝ) ^ (z + 2)) = (k : ℝ) := by
    rw [Real.rpow_neg (by norm_num)]
    field_simp
  unfold logLower
  calc
    c * unconstrainedRate z k ε / logScale k ε ^ p ≤ c * unconstrainedRate z k ε :=
      div_le_self (mul_nonneg hc hnonneg) hden
    _ ≤ c * ((k : ℝ) * (4 : ℝ) ^ (z + 2)) := mul_le_mul_of_nonneg_left hrate hc
    _ ≤ (4 : ℝ) ^ (-(z + 2)) * ((k : ℝ) * (4 : ℝ) ^ (z + 2)) :=
      mul_le_mul_of_nonneg_right hcbound (by positivity)
    _ = _ := hcancel

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Filter Real
open scoped Topology

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real

theorem select_pattern_dimension (d₀ : ℕ) (X L : ℝ)
    (hX : (2:ℝ)*4^d₀ ≤ X) (hL : 1 ≤ L) (hu : X ≤ exp (2*L)) :
    ∃ j : ℕ, d₀ ≤ j ∧ (2:ℝ)^(2*j+1) ≤ X ∧ X < 4*2^(2*j+1) ∧
      (∀ i : ℕ, (2:ℝ)^(2*i+1) ≤ X → i ≤ j) ∧
      (2*j+2:ℕ) ≤ (2/log 2+1)*L := by
  have hpow (i : ℕ) : (2:ℝ)^(2*i+1) = 2*4^i := by
    rw [pow_succ,pow_mul]; norm_num; ring
  have he : ∃ n : ℕ, X < (2:ℝ)*4^(n+1) := by
    obtain ⟨n,hn⟩ := exists_nat_gt X
    have hn' : (n:ℝ) < (2:ℝ)^n := by exact_mod_cast Nat.lt_two_pow_self
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) n
    refine ⟨n,?_⟩
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0:ℝ)<4) n]
  let j := Nat.find he
  have hj : X < (2:ℝ)*4^(j+1) := Nat.find_spec he
  have hlow : (2:ℝ)*4^j ≤ X := by
    cases hj₀ : j with
    | zero => simpa [hj₀] using (show (2:ℝ)*4^0 ≤ X from
        (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)) (by norm_num : (0:ℝ) ≤ 2)).trans hX)
    | succ u =>
      apply le_of_not_gt
      intro hn
      have h := Nat.find_min he (show u < j by omega)
      exact h (by simpa [hj₀] using hn)
  have hmax (i : ℕ) (hi : (2:ℝ)*4^i ≤ X) : i ≤ j := by
    by_contra! hh
    have hh' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show j+1 ≤ i by omega)
    linarith
  refine ⟨j,hmax _ hX,(hpow j) ▸ hlow,?_,?_⟩
  · rw [hpow, pow_succ] at *
    linarith
  · refine ⟨fun i hi => hmax _ ((hpow i) ▸ hi),?_⟩
    have hp := (Real.exp_le_exp.mp (show exp (((2*j+1:ℕ):ℝ)*log 2) ≤ exp (2*L) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2),hpow]
      exact hlow.trans hu))
    have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hh := (le_div_iff₀ hl).2 hp
    push_cast at hh ⊢
    rw [show (2/log 2+1)*L=2*L/log 2+L by ring]
    linarith
end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Real

theorem section11_cloud_dimension (j₀ : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t L : ℝ, 0 < t → 1 ≤ L → t⁻¹ ≤ Real.exp L →
      1 ≤ C*t^2*L^12 ∨ ∃ j : ℕ, j₀ ≤ j ∧
        let d : ℝ := (2*j+2:ℕ)
        let N : ℝ := 2^(2*j+1)
        d ≤ (2/Real.log 2+1)*L ∧ b*L^2 ≤ N ∧
        t*Real.sqrt N*d^4*Real.sqrt L ≤ a ∧ c ≤ N*t^2*L^10 := by
  let M := 2/Real.log 2 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let A := min 1 (a/M^4)
  have hA : 0 < A := lt_min zero_lt_one (div_pos ha (pow_pos hM _))
  let C := max (2*4^j₀) (4*b)/A^2
  have hC : 0 < C := div_pos (lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos (by norm_num) _))
      (le_max_left _ _)) (sq_pos_of_pos hA)
  refine ⟨C,A^2/4,hC,by positivity,?_⟩
  intro t L ht hL htexp
  have hL₀ : 0 < L := by linarith
  let V := t*L^5
  have hV : 0 < V := mul_pos ht (pow_pos hL₀ _)
  let X := (A/V)^2
  have hXid : X*V^2 = A^2 := by dsimp [X]; field_simp
  have hVL : V^2*L^2 = t^2*L^12 := by dsimp [V]; ring
  have hVL' : V^2 = t^2*L^10 := by dsimp [V]; ring
  let D := max (2*4^j₀) (4*b)
  have hsmall (h : X ≤ D*L^2) : 1 ≤ C*t^2*L^12 := by
    have h' := mul_le_mul_of_nonneg_right h (sq_nonneg V)
    change 1 ≤ (D/A^2)*t^2*L^12
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hA)]
    dsimp only [D]
    dsimp only [D] at h'
    have h₀ := congrArg (fun v : ℝ => (max (2*4^j₀) (4*b))*v) hVL
    nlinarith only [h',hXid,h₀]
  by_cases hx : (2:ℝ)*4^j₀ ≤ X
  · have hAV : A/V ≤ t⁻¹ := by
      rw [← one_div,div_le_div_iff₀ hV ht]
      have hAt : A*t ≤ 1*t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le
      have h := one_le_pow₀ hL (n:=5)
      dsimp only [V]; nlinarith only [hAt,mul_le_mul_of_nonneg_left h ht.le]
    have hbound : X ≤ exp (2*L) := by
      rw [show (2:ℝ)*L=L+L by ring,Real.exp_add,← sq]
      exact pow_le_pow_left₀ (div_nonneg hA.le hV.le) (hAV.trans htexp) 2
    obtain ⟨j,hj,hN,hN',_,hd⟩ := select_pattern_dimension j₀ X L hx hL hbound
    let N : ℝ := 2^(2*j+1)
    by_cases hNbig : b*L^2 ≤ N
    · right
      refine ⟨j,hj,hd,hNbig,?_,?_⟩
      · have hroot : sqrt N ≤ A/V := Real.sqrt_le_iff.mpr ⟨(div_pos hA hV).le,hN⟩
        have hp := (le_div_iff₀ hV).mp hroot
        have hDL : ((2*j+2:ℕ):ℝ)^4 ≤ (M*L)^4 := pow_le_pow_left₀ (by positivity) hd 4
        have hsL : sqrt L ≤ L := Real.sqrt_le_iff.mpr ⟨hL₀.le,by nlinarith [mul_nonneg hL₀.le (sub_nonneg.mpr hL)]⟩
        have h₁ := mul_le_mul hDL hsL (sqrt_nonneg _) (by positivity)
        have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg ht.le (sqrt_nonneg N))
        have h₃ := mul_le_mul_of_nonneg_right hp (pow_nonneg hM.le 4)
        have h₄ := (le_div_iff₀ (pow_pos hM 4)).mp (min_le_right (1:ℝ) (a/M^4))
        change t*sqrt N*_ ^4*sqrt L ≤ a
        change A*M^4 ≤ a at h₄
        dsimp only [V] at h₃; nlinarith only [h₂,h₃,h₄]
      · have hh := mul_le_mul_of_nonneg_right (le_of_lt hN') (sq_nonneg V)
        change A^2/4 ≤ N*t^2*L^10
        change X*V^2 ≤ 4*N*V^2 at hh
        rw [hXid,hVL'] at hh; linarith
    · left; apply hsmall
      have hl : X < 4*N := hN'
      calc
        _ ≤ (4*b)*L^2 := by linarith [lt_of_not_ge hNbig]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · left; apply hsmall
    have hD : 0 ≤ D := le_trans (by positivity : (0:ℝ) ≤ 2*4^j₀) (le_max_left _ _)
    exact ((lt_of_not_ge hx).le.trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right hD (one_le_pow₀ hL))

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Finset Real

abbrev Axis (B q N : ℕ) := Unit ⊕ (Fin B ⊕ (Fin q ⊕ Fin N))
abbrev Labels (H q B : ℕ) := Fin H × Fin q × Fin B

def coords {B q N : ℕ} (o : ℝ) (e : Fin B → ℝ) (f : Fin q → ℝ) (u : Fin N → ℝ) :
    Axis B q N → ℝ := Sum.elim (fun _ => o) (Sum.elim e (Sum.elim f u))

def point {H B q N : ℕ} (T R : ℝ) (a : Labels H q B) : Euclidean (Fintype.card (Axis B q N)) :=
  toCoordinates (coords (T*a.1) (spike a.2.2 R) (spike a.2.1 1) (0 : Fin N → ℝ))

def anchor {H B q N : ℕ} (T R : ℝ) (h : Fin H) (j : Fin B) : Euclidean (Fintype.card (Axis B q N)) :=
  toCoordinates (coords (T*h) (spike j R) (0 : Fin q → ℝ) (0 : Fin N → ℝ))

def anchorQuery {H B q N : ℕ} (T R : ℝ) :
    Fin (Fintype.card (Fin H × Fin B)) → Euclidean (Fintype.card (Axis B q N)) :=
  fun i => let a := (Fintype.equivFin (Fin H × Fin B)).symm i; anchor T R a.1 a.2

theorem reserve {H B q N : ℕ} (T R : ℝ) (Q : WeightedPointSet (Euclidean (Fintype.card (Axis B q N))))
    (hQ : Q.supportSize < N) :
    ∃ u : Euclidean (Fintype.card (Axis B q N)), normSq u = 1 ∧
      (∀ x ∈ Q.support, dot x u = 0) ∧
      (∀ a : Labels H q B, dot (point T R a) u = 0) ∧
      (∀ h : Fin H, ∀ j : Fin B, dot (anchor T R h j) u = 0) := by
  let v := fun x : Q.support => fun i : Fin N =>
    fromCoordinates (V:=Axis B q N) x.val (.inr (.inr (.inr i)))
  obtain ⟨w,hw,horth⟩ := exists_unit_orthogonal v
    (by simpa [WeightedPointSet.supportSize] using hQ)
  let w' := coords (B:=B) (q:=q) 0 0 0 w
  refine ⟨toCoordinates w', ?_, ?_, ?_, ?_⟩
  · rw [normSq_toCoordinates]; simpa [w',coords,normSq,dot,Fintype.sum_sum_type] using hw
  · intro x hx; rw [dot_comm,dot_toCoordinates_left]
    simpa [w',v,coords,dot,Fintype.sum_sum_type] using horth ⟨x,hx⟩
  · intro a; rw [point,dot_toCoordinates]; simp [w',coords,dot,Fintype.sum_sum_type]
  · intro h j; rw [anchor,dot_toCoordinates]; simp [w',coords,dot,Fintype.sum_sum_type]

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset

theorem coarse_select_sparse_copy {I : Type*} [Fintype I] [Nonempty I]
    (occupied movement bad : I → ℝ) {M E B : ℝ}
    (hM : 0 < M) (hE : 0 < E) (hB : 0 < B)
    (ho : ∀ i, 0 ≤ occupied i) (hm : ∀ i, 0 ≤ movement i) (hb : ∀ i, 0 ≤ bad i)
    (hocc : ∑ i, occupied i ≤ Fintype.card I * M / 16)
    (hmov : ∑ i, movement i ≤ Fintype.card I * E)
    (hbad : ∑ i, bad i ≤ Fintype.card I * B) :
    ∃ i, occupied i ≤ M/2 ∧ movement i ≤ 4*E ∧ bad i ≤ 4*B := by
  let score i := occupied i/(M/2) + movement i/(4*E) + bad i/(4*B)
  have hM' : 0 < M/2 := by positivity
  have hE' : 0 < 4*E := by positivity
  have hB' : 0 < 4*B := by positivity
  have hsum : ∑ i, score i < (Fintype.card I : ℝ) := by
    simp only [score, sum_add_distrib, ← sum_div]
    have h₁ : (∑ i, occupied i)/(M/2) ≤ Fintype.card I / (8:ℝ) :=
      (div_le_iff₀ hM').mpr (by linarith)
    have h₂ : (∑ i, movement i)/(4*E) ≤ Fintype.card I / (4:ℝ) :=
      (div_le_iff₀ hE').mpr (by linarith)
    have h₃ : (∑ i, bad i)/(4*B) ≤ Fintype.card I / (4:ℝ) :=
      (div_le_iff₀ hB').mpr (by linarith)
    have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    linarith
  obtain ⟨i, hi⟩ : ∃ i, score i < 1 := by
    by_contra! h
    have hall := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) => h i)
    simpa using hall.trans_lt hsum
  have hm₀ := div_nonneg (hm i) hE'.le
  have hb₀ := div_nonneg (hb i) hB'.le
  have ho₀ := div_nonneg (ho i) hM'.le
  dsimp only [score] at hi
  exact ⟨i, (div_le_one hM').mp (by linarith),
    (div_le_one hE').mp (by linarith), (div_le_one hB').mp (by linarith)⟩

theorem coarse_far_cost {I : Type*} (s : Finset I) (w ρ a b : I → ℝ)
    {R T z : ℝ} (hz : 1 ≤ z) (hR : 0 ≤ R) (hT : 0 < T) (hsep : 60*R ≤ T)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hfar : ∀ i ∈ s, T/20 ≤ ρ i)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ |a i-ρ i| ≤ 3*R)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ |b i-ρ i| ≤ 3*R) :
    ∑ i ∈ s, w i*|a i^z-b i^z| ≤
      (120*z*(2:ℝ)^(z-1)*R/T)*∑ i ∈ s, w i*ρ i^z := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm _ (w i)]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  have hr := hfar i hi
  have hr₀ : 0 < ρ i := by linarith
  obtain ⟨ha₀,ha₁⟩ := ha i hi
  obtain ⟨hb₀,hb₁⟩ := hb i hi
  rw [abs_le] at ha₁ hb₁
  have hd : |a i-b i| ≤ 6*R := abs_le.mpr ⟨by linarith, by linarith⟩
  have hL := rpow_lipschitz_interval z hz (2*ρ i) (by positivity)
    (b i) (a i) ⟨hb₀,by linarith⟩ ⟨ha₀,by linarith⟩
  apply hL.trans
  apply (mul_le_mul_of_nonneg_left hd (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))).trans
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr₀.le]
  have hcancel : ρ i^(z-1)*ρ i = ρ i^z := by
    rw [← Real.rpow_add_one hr₀.ne', sub_add_cancel]
  rw [← hcancel, div_mul_eq_mul_div, le_div_iff₀ hT]
  have h := mul_le_mul_of_nonneg_left (show T ≤ 20*ρ i by linarith)
    (show 0 ≤ 6*z*(2:ℝ)^(z-1)*R*ρ i^(z-1) by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)) hR)
        (Real.rpow_nonneg hr₀.le _))
  linarith only [h]

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

theorem finiteMin_equivalence [Nonempty I] [Nonempty J] (e : I ≃ J) (f : J → ℝ) :
    finiteMin (fun i => f (e i))=finiteMin f := by
  apply le_antisymm
  · apply le_finiteMin
    intro j
    simpa using finiteMin_le (fun i => f (e i)) (e.symm j)
  · apply le_finiteMin
    intro i
    exact finiteMin_le _ _

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
variable {B q D r s : ℕ}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
variable {B q D r s : ℕ}

attribute [local instance] Classical.propDecidable

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
variable {B q D r s : ℕ}

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Finset Real

def labeledDistance {d : ℕ} {I : Type*} [Fintype I] (C : I → Euclidean d) (x : Euclidean d) :=
  finiteMin (fun i => euclideanDistance x (C i))

theorem labeled_coreset_query {d k : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (P Q : WeightedPointSet (Euclidean d)) {z ε : ℝ} (hz : 0 ≤ z)
    (hcore : IsUnconstrainedCoreset P Q k z ε) (C : I → Euclidean d) (hI : Fintype.card I ≤ k) :
    |Q.sum (fun x => labeledDistance C x^z)-P.sum (fun x => labeledDistance C x^z)| ≤
      ε*P.sum (fun x => labeledDistance C x^z) := by
  classical
  let e := (Fintype.equivFin I).symm
  let C' := fun i => C (e i)
  haveI : Nonempty (Fin (Fintype.card I)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  have h (x) : nearestDistance C' x = labeledDistance C x :=
    finiteMin_equivalence e (fun i => euclideanDistance x (C i))
  have hc := hcore _ Fintype.card_pos hI C'
  simp only [unconstrainedCost_eq_nearest _ _ hz,h] at hc
  exact hc

theorem near_pair_comparison {d k : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (P Q : WeightedPointSet (Euclidean d)) {z ε : ℝ} (hz : 1 ≤ z)
    (hcore : IsUnconstrainedCoreset P Q k z ε)
    (C : I → Euclidean d) (C' : J → Euclidean d)
    (hI : Fintype.card I ≤ k) (hJ : Fintype.card J ≤ k)
    (near : Finset (Euclidean d)) (hnear : near ⊆ Q.support)
    (ρ g : Euclidean d → ℝ) {R T : ℝ} (hR : 0 ≤ R) (hT : 0 < T) (hsep : 60*R ≤ T)
    (hfar : ∀ x ∈ Q.support \ near, T/20 ≤ ρ x)
    (hC : ∀ x ∈ Q.support \ near, |labeledDistance C x-ρ x| ≤ 3*R)
    (hC' : ∀ x ∈ Q.support \ near, |labeledDistance C' x-ρ x| ≤ 3*R)
    (hg : ∀ x ∈ near, labeledDistance C x^z-labeledDistance C' x^z = g x) :
    |(∑ x ∈ near, Q.weight x*g x) -
      P.sum (fun x => labeledDistance C x^z-labeledDistance C' x^z)| ≤
      ε*(P.sum (fun x => labeledDistance C x^z)+P.sum (fun x => labeledDistance C' x^z)) +
      (120*z*(2:ℝ)^(z-1)*R/T)*(∑ x ∈ Q.support \ near, Q.weight x*ρ x^z) := by
  classical
  let D := fun x => labeledDistance C x^z-labeledDistance C' x^z
  let far := Q.support \ near
  let F := ∑ x ∈ far, Q.weight x*D x
  have H := paired_query_error _ _ _ _ ε (labeled_coreset_query P Q (by linarith) hcore C hI)
    (labeled_coreset_query P Q (by linarith) hcore C' hJ)
  have hsum (S : WeightedPointSet (Euclidean d)) : S.sum (fun x => labeledDistance C x^z) -
      S.sum (fun x => labeledDistance C' x^z) = S.sum D := by
    simp only [WeightedPointSet.sum,D,mul_sub,sum_sub_distrib]
  rw [hsum Q,hsum P] at H
  have hd : Q.sum D = (∑ x ∈ near, Q.weight x*g x)+F := by
    rw [add_comm]; dsimp only [F,far,WeightedPointSet.sum]
    calc
      _ = (∑ x ∈ Q.support \ near, Q.weight x*D x)+∑ x ∈ near, Q.weight x*D x :=
        (sum_sdiff hnear).symm
      _ = _ := by congr 1; exact sum_congr rfl (fun x hx => congrArg (Q.weight x*·) (hg x hx))
  have hF : |F| ≤ (120*z*(2:ℝ)^(z-1)*R/T)*∑ x ∈ far, Q.weight x*ρ x^z := by
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [abs_mul,abs_of_nonneg (Q.nonneg _)]
    exact coarse_far_cost far Q.weight ρ (labeledDistance C) (labeledDistance C') hz hR hT hsep
      (fun x _ => Q.nonneg x) hfar
      (fun x hx => ⟨le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _),hC x hx⟩)
      (fun x hx => ⟨le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _),hC' x hx⟩)
  have h := abs_sub (Q.sum D-P.sum D) F
  rw [hd] at h H
  rw [show (∑ x ∈ near, Q.weight x*g x)+F-P.sum D-F =
      (∑ x ∈ near, Q.weight x*g x)-P.sum D by ring] at h
  exact h.trans (add_le_add H hF)

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Finset Real

def replaceCopy {H B q N : ℕ} {I : Type*} (T R : ℝ) (h : Fin H)
    (C : I → Euclidean (Fintype.card (Axis B q N))) :
    ({l : Fin H // l ≠ h} × Fin B) ⊕ I → Euclidean (Fintype.card (Axis B q N))
  | .inl (l,j) => anchor T R l.val j
  | .inr i => C i

def origin {B q N H : ℕ} (T : ℝ) (h : Fin H) : Euclidean (Fintype.card (Axis B q N)) :=
  toCoordinates (coords (T*h) 0 0 (0 : Fin N → ℝ))

theorem origin_separation {B q N H : ℕ} {T : ℝ} (hT : 0 ≤ T) (i j : Fin H) (hij : i ≠ j) :
    T ≤ euclideanDistance (origin (B:=B) (q:=q) (N:=N) T i) (origin T j) := by
  have h : (1:ℝ) ≤ |(i:ℝ)-(j:ℝ)| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
      rw [abs_of_neg (by linarith : (i:ℝ)-(j:ℝ) < 0)]; linarith
    · have hh : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
      rw [abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)-(j:ℝ))]; linarith
  rw [euclideanDistance,origin,origin,squaredDistance_toCoordinates]
  simp [squaredDistance,coords,Fintype.sum_sum_type,
    ← mul_sub,Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg hT]
  exact le_mul_of_one_le_right hT h

theorem anchor_radius {B q N H : ℕ} (T R : ℝ) (hR : 0 ≤ R) (h : Fin H) (j : Fin B) :
    euclideanDistance (origin (q:=q) (N:=N) T h) (anchor T R h j) = R := by
  rw [euclideanDistance,origin,anchor,squaredDistance_toCoordinates]
  simp [squaredDistance,coords,Fintype.sum_sum_type,spike,Real.sqrt_sq hR]

theorem replace_active_minimum {H B q N : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (T R : ℝ) (h : Fin H) (C : I → Euclidean (Fintype.card (Axis B q N)))
    (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R)
    (hR : 0 ≤ R) (hT : 20*R ≤ T) (x : Euclidean (Fintype.card (Axis B q N)))
    (hx : euclideanDistance x (origin T h) ≤ T/10) :
    labeledDistance (replaceCopy T R h C) x = labeledDistance C x := by
  obtain ⟨i,hi⟩ := finiteMin_attained (fun i => euclideanDistance x (C i))
  apply le_antisymm ((finiteMin_le _ (Sum.inr i)).trans_eq hi)
  apply le_finiteMin
  intro j
  cases j with
  | inr j => exact finiteMin_le _ j
  | inl p =>
    obtain ⟨l,j⟩ := p
    change labeledDistance C x ≤ euclideanDistance x (anchor T R l.val j)
    change euclideanDistance x (C i) = labeledDistance C x at hi
    rw [← hi]
    have hl := origin_separation (B:=B) (q:=q) (N:=N) (by linarith : 0 ≤ T) h l.val l.property.symm
    have h₁ := euclideanDistance_triangle x (origin T h) (C i)
    have h₂ := euclideanDistance_triangle (origin (B:=B) (q:=q) (N:=N) T h) x (origin T l.val)
    have h₃ := euclideanDistance_triangle x (anchor T R l.val j) (origin T l.val)
    rw [euclideanDistance_comm (origin T h) x] at h₂
    rw [euclideanDistance_comm (anchor T R l.val j) _,anchor_radius T R (by linarith)] at h₃
    linarith [hC i]

theorem replace_inactive_minimum {H B q N : ℕ} [NeZero B] {I : Type*} [Fintype I] [Nonempty I]
    (T R : ℝ) (h l : Fin H) (hl : l ≠ h) (C : I → Euclidean (Fintype.card (Axis B q N)))
    (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R)
    (hR : 0 ≤ R) (hT : 20*R ≤ T) (x : Euclidean (Fintype.card (Axis B q N)))
    (hx : euclideanDistance x (origin T l) ≤ T/10) :
    labeledDistance (replaceCopy T R h C) x = labeledDistance (anchor (q:=q) (N:=N) T R l) x := by
  obtain ⟨i,hi⟩ := finiteMin_attained (fun i : Fin B => euclideanDistance x (anchor T R l i))
  apply le_antisymm ((finiteMin_le _ (Sum.inl (⟨l,hl⟩,i))).trans_eq hi)
  apply le_finiteMin
  have h₁ := euclideanDistance_triangle x (origin T l) (anchor T R l i)
  rw [anchor_radius T R (by linarith)] at h₁
  have hother (b : Fin H) (hb : l ≠ b) (y : Euclidean (Fintype.card (Axis B q N)))
      (hy : euclideanDistance (origin T b) y ≤ 2*R) :
      euclideanDistance x (anchor T R l i) ≤ euclideanDistance x y := by
    have hs := origin_separation (B:=B) (q:=q) (N:=N) (by linarith : 0 ≤ T) l b hb
    have h₂ := euclideanDistance_triangle (origin T l) x (origin T b)
    have h₃ := euclideanDistance_triangle x y (origin T b)
    rw [euclideanDistance_comm (origin T l) x] at h₂
    rw [euclideanDistance_comm y (origin T b)] at h₃
    linarith
  intro j
  cases j with
  | inr j =>
    apply hi.ge.trans
    apply hother h hl
    exact hC j
  | inl p =>
    obtain ⟨⟨b,hb⟩,j⟩ := p
    by_cases he : l=b
    · subst b; exact finiteMin_le _ j
    · apply hi.ge.trans
      apply hother b he
      rw [replaceCopy,anchor_radius T R (by linarith)]; linarith

theorem labeled_square {d : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (C : I → Euclidean d) (x : Euclidean d) :
    labeledDistance C x ^ 2 = finiteMin (fun j => squaredDistance x (C j)) := by
  have hs (j : I) : euclideanDistance x (C j)^2 = squaredDistance x (C j) :=
    Real.sq_sqrt (squaredDistance_nonneg _ _)
  obtain ⟨j,hj⟩ := finiteMin_attained (fun j => euclideanDistance x (C j))
  change (finiteMin _)^2 = _
  apply le_antisymm (le_finiteMin _ _ (fun i => (pow_le_pow_left₀ (le_finiteMin _ _ (fun j =>
    euclideanDistance_nonneg x (C j))) (finiteMin_le _ i) 2).trans_eq (hs i)))
  rw [← hj, hs]; exact finiteMin_le _ _

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Real Finset
set_option maxHeartbeats 1200000

theorem replace_anchor_distance {H B q N : ℕ} [NeZero H] [NeZero B] {I : Type*} [Fintype I] [Nonempty I]
    (T R : ℝ) (hR : 0 ≤ R) (h : Fin H) (C : I → Euclidean (Fintype.card (Axis B q N)))
    (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R) (x : Euclidean (Fintype.card (Axis B q N))) :
    |labeledDistance (replaceCopy T R h C) x-nearestDistance (anchorQuery (H:=H) T R) x| ≤ 3*R := by
  classical
  let e := Fintype.equivFin (Fin H × Fin B)
  let A := fun a : Fin H × Fin B => anchor (q:=q) (N:=N) T R a.1 a.2
  have he : nearestDistance (anchorQuery (H:=H) T R) x = labeledDistance A x :=
    finiteMin_equivalence e.symm (fun a => euclideanDistance x (A a))
  rw [he]
  let J := ({l : Fin H // l ≠ h} × Fin B) ⊕ I
  haveI : Nonempty J := ⟨Sum.inr (Classical.choice inferInstance)⟩
  let F := replaceCopy T R h C
  have ht (i : I) (j : Fin B) : euclideanDistance (C i) (anchor T R h j) ≤ 3*R := by
    have ht := euclideanDistance_triangle (C i) (origin T h) (anchor T R h j)
    rw [euclideanDistance_comm (C i) (origin T h),anchor_radius T R hR] at ht
    linarith [hC i]
  have hcA (j : J) : ∃ a : Fin H × Fin B, euclideanDistance (F j) (A a) ≤ 3*R := by
    cases j with
    | inl a => exact ⟨(a.1.val,a.2),by change euclideanDistance (anchor (q:=q) (N:=N) T R a.1.val a.2) (anchor T R a.1.val a.2) ≤ _; rw [euclideanDistance_self]; linarith⟩
    | inr i => exact ⟨(h,0),ht i 0⟩
  have hAc (a : Fin H × Fin B) : ∃ j : J, euclideanDistance (A a) (F j) ≤ 3*R := by
    obtain ⟨l,j⟩ := a
    by_cases hl : l=h
    · subst l
      let i : I := Classical.choice inferInstance
      exact ⟨.inr i, by rw [euclideanDistance_comm]; exact ht i j⟩
    · refine ⟨.inl (⟨l,hl⟩,j),?_⟩
      change euclideanDistance (anchor T R l j) (anchor T R l j) ≤ 3*R
      rw [euclideanDistance_self]; linarith
  obtain ⟨a,ha⟩ := finiteMin_attained (fun a => euclideanDistance x (A a))
  obtain ⟨j,hj⟩ := finiteMin_attained (fun j : J => euclideanDistance x (F j))
  obtain ⟨a',ha'⟩ := hcA j
  obtain ⟨j',hj'⟩ := hAc a
  have h₁ := (finiteMin_le (fun a => euclideanDistance x (A a)) a').trans (euclideanDistance_triangle x (F j) _)
  have h₂ := (finiteMin_le (fun j : J => euclideanDistance x (F j)) j').trans (euclideanDistance_triangle x (A a) _)
  change |(finiteMin fun j : J => euclideanDistance x (F j)) - finiteMin (fun a => euclideanDistance x (A a))| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def nearSites {H B q N : ℕ} (T : ℝ) (h : Fin H)
    (Q : WeightedPointSet (Euclidean (Fintype.card (Axis B q N)))) :=
  Q.support.filter (fun x => euclideanDistance x (origin T h) ≤ T/10)

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Finset Real

variable {H B q N : ℕ} [NeZero H] [NeZero B]
abbrev Ambient (B q N : ℕ) := Euclidean (Fintype.card (Axis B q N))

def owner (T R : ℝ) (x : Ambient B q N) : Fin H × Fin B :=
  Classical.choose (finiteMin_attained (fun a : Fin H × Fin B => euclideanDistance x (anchor T R a.1 a.2)))

theorem owner_distance (T R : ℝ) (x : Ambient B q N) :
    euclideanDistance x (anchor T R (owner (H:=H) T R x).1 (owner (H:=H) T R x).2) =
      nearestDistance (anchorQuery (H:=H) T R) x := by
  have hc := Classical.choose_spec (finiteMin_attained (fun a : Fin H × Fin B =>
    euclideanDistance x (anchor T R a.1 a.2)))
  exact hc.trans (finiteMin_equivalence (Fintype.equivFin (Fin H × Fin B)).symm
    (fun a => euclideanDistance x (anchor T R a.1 a.2))).symm

theorem near_owner (T R : ℝ) (hR : 0 ≤ R) (hT : 20*R ≤ T) (hTpos : 0 < T)
    (h : Fin H) (x : Ambient B q N) (hx : euclideanDistance x (origin T h) ≤ T/10) :
    (owner T R x).1 = h := by
  let a := owner (H:=H) T R x
  by_contra he
  have hsep := origin_separation (B:=B) (q:=q) (N:=N) hTpos.le h a.1 (Ne.symm he)
  have hown := owner_distance (H:=H) T R x
  let e := Fintype.equivFin (Fin H × Fin B)
  have hbound := nearestDistance_le (anchorQuery (B:=B) (q:=q) (N:=N) T R) x (e (h,0))
  have hh : anchorQuery (B:=B) (q:=q) (N:=N) T R (e (h,0)) = anchor T R h (0:Fin B) := by simp [anchorQuery,e]
  rw [hh] at hbound
  have t₁ := euclideanDistance_triangle x (origin T h) (anchor T R h (0:Fin B))
  have t₂ := euclideanDistance_triangle (origin T h) x (origin T a.1)
  have t₃ := euclideanDistance_triangle x (anchor T R a.1 a.2) (origin T a.1)
  rw [anchor_radius T R hR] at t₁
  rw [euclideanDistance_comm (origin T h) x] at t₂
  rw [euclideanDistance_comm (anchor T R a.1 a.2) _,anchor_radius T R hR] at t₃
  change euclideanDistance x (anchor T R a.1 a.2) = _ at hown
  linarith

def ownedSites (T R : ℝ) (h : Fin H) (Q : WeightedPointSet (Ambient B q N)) :=
  Q.support.filter (fun x => (owner T R x).1 = h)

theorem local_owner_distance {I : Type*} [Fintype I] [Nonempty I] (T R : ℝ) (hR : 0 ≤ R)
    (h : Fin H) (C : I → Ambient B q N) (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R)
    (x : Ambient B q N) (hx : (owner T R x).1=h) :
    |labeledDistance C x-nearestDistance (anchorQuery (H:=H) T R) x| ≤ 3*R := by
  let a := owner (H:=H) T R x
  obtain ⟨i,hi⟩ := finiteMin_attained (fun i => euclideanDistance x (C i))
  have t := euclideanDistance_triangle (C i) (origin T h) (anchor T R h a.2)
  rw [euclideanDistance_comm (C i) (origin T h),anchor_radius T R hR] at t
  have hbound := abs_euclideanDistance_sub_le (C i) (anchor T R h a.2) x
  rw [euclideanDistance_comm (C i) x,euclideanDistance_comm (anchor T R h a.2) x] at hbound
  have hown := owner_distance (H:=H) T R x
  change euclideanDistance x (anchor T R a.1 a.2) = _ at hown
  change a.1=h at hx
  rw [hx] at hown
  change euclideanDistance x (C i) = labeledDistance C x at hi
  rw [hi,hown] at hbound
  exact hbound.trans (by linarith [hC i])

theorem owned_bad_bound {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (T R z : ℝ) (hR : 1 ≤ R) (hz : 0 ≤ z) (h : Fin H) (C : I → Ambient B q N)
    (C' : J → Ambient B q N) (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R)
    (hC' : ∀ i, euclideanDistance (origin T h) (C' i) ≤ 2*R)
    (x : Ambient B q N) (hx : (owner T R x).1=h) :
    let ρ := nearestDistance (anchorQuery (H:=H) T R) x
    |labeledDistance C x^z-labeledDistance C' x^z| ≤ 4^z*R^z*(1+ρ^z) := by
  intro ρ
  have hρ : 0 ≤ ρ := nearestDistance_nonneg _ _
  have hR₀ : 0 ≤ R := by linarith
  have hbound {L : Type} [Fintype L] [Nonempty L] (F : L → Ambient B q N)
      (hF : ∀ i, euclideanDistance (origin T h) (F i) ≤ 2*R) :
      labeledDistance F x^z ≤ 4^z*R^z*(1+ρ^z) := by
    have hd := (abs_le.mp (local_owner_distance T R hR₀ h F hF x hx)).2
    change labeledDistance F x-ρ ≤ 3*R at hd
    have h₀ : 0 ≤ labeledDistance F x := le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _)
    rcases le_total ρ 1 with hr | hr
    · have h' := Real.rpow_le_rpow h₀ (show labeledDistance F x ≤ 4*R by linarith) hz
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hR₀] at h'
      exact h'.trans (le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg hρ z]))
    · have h' := Real.rpow_le_rpow h₀ (show labeledDistance F x ≤ (4*R)*ρ by
        nlinarith only [hd,hR,hr,mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hr)]) hz
      rw [Real.mul_rpow (by positivity) hρ,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hR₀] at h'
      exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h₀ (F : I → Ambient B q N) : 0 ≤ labeledDistance F x^z :=
    Real.rpow_nonneg (le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _)) _
  have h₀' : 0 ≤ labeledDistance C' x^z :=
    Real.rpow_nonneg (le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _)) _
  exact abs_le.mpr ⟨by linarith only [hbound C' hC',h₀ C],by linarith only [hbound C hC,h₀']⟩

theorem owned_far_gain {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (T R z : ℝ) (hz : 1 ≤ z) (hR : 0 ≤ R) (hT : 60*R ≤ T) (hTpos : 0 < T)
    (h : Fin H) (C : I → Ambient B q N) (C' : J → Ambient B q N)
    (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R)
    (hC' : ∀ i, euclideanDistance (origin T h) (C' i) ≤ 2*R)
    (Q : WeightedPointSet (Ambient B q N)) :
    let ρ := nearestDistance (anchorQuery (H:=H) (B:=B) (q:=q) (N:=N) T R)
    let f := ownedSites T R h Q \ nearSites T h Q
    |∑ x ∈ f, Q.weight x*(labeledDistance C x^z-labeledDistance C' x^z)| ≤
      (120*z*(2:ℝ)^(z-1)*R/T)*Q.sum (fun x => ρ x^z) := by
  classical
  intro ρ f
  have hr (x) (hx : x ∈ f) : (owner T R x).1=h := (mem_filter.mp (mem_sdiff.mp hx).1).2
  have hf (x) (hx : x ∈ f) : T/20 ≤ ρ x := by
    have hxQ := (mem_filter.mp (mem_sdiff.mp hx).1).1
    have hn : ¬ euclideanDistance x (origin T h) ≤ T/10 :=
      fun ha => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxQ,ha⟩)
    let a := owner (H:=H) T R x
    have ho := owner_distance (H:=H) T R x
    change euclideanDistance x (anchor T R a.1 a.2) = ρ x at ho
    have hh : a.1=h := hr x hx
    rw [hh] at ho
    have ht := euclideanDistance_triangle x (anchor T R h a.2) (origin T h)
    rw [ho,euclideanDistance_comm (anchor T R h a.2) _,anchor_radius T R hR] at ht
    linarith
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul,abs_of_nonneg (Q.nonneg _)]
  apply (coarse_far_cost f Q.weight ρ (labeledDistance C) (labeledDistance C') hz hR hTpos hT
    (fun x _ => Q.nonneg x) hf
    (fun x hx => ⟨le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _),local_owner_distance T R hR h C hC x (hr x hx)⟩)
    (fun x hx => ⟨le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _),local_owner_distance T R hR h C' hC' x (hr x hx)⟩)).trans
  have hz0 : 0 < z := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).1)
  exact fun x _ _ => mul_nonneg (Q.nonneg x) (Real.rpow_nonneg (nearestDistance_nonneg _ _) _)

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u v

theorem finite_injective_selection {I : Type u} [Finite I] {X : Type v}
    (s : I → Set X) (hs : ∀ i, (s i).Infinite) :
    ∃ f : I → X, Function.Injective f ∧ ∀ i, f i ∈ s i := by
  let P : Type u → Prop := fun A => ∀ s : A → Set X,
    (∀ i, (s i).Infinite) → ∃ f : A → X, Function.Injective f ∧ ∀ i, f i ∈ s i
  have hP : P I := by
    apply Finite.induction_empty_option (P := P) ?_ ?_ ?_ I
    · intro A B e ih s hs
      obtain ⟨f, hfi, hfs⟩ := ih (fun a => s (e a)) (fun a => hs (e a))
      exact ⟨fun b => f (e.symm b), hfi.comp e.symm.injective,
        fun b => by simpa only [e.apply_symm_apply] using hfs (e.symm b)⟩
    · intro s hs
      exact ⟨fun i => PEmpty.elim i, fun i => PEmpty.elim i, fun i => PEmpty.elim i⟩
    · intro A _ ih s hs
      obtain ⟨f, hfi, hfs⟩ := ih (fun a => s (some a)) (fun a => hs (some a))
      obtain ⟨x, hxs, hxf⟩ := (hs none).exists_notMem_finset (Finset.univ.image f)
      refine ⟨fun a => a.elim x f, ?_, ?_⟩
      · intro a b hab
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some b =>
            exact False.elim (hxf (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hab.symm⟩))
        | some a =>
          cases b with
          | none =>
            exact False.elim (hxf (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hab⟩))
          | some b => exact congrArg some (hfi hab)
      · intro a
        cases a with
        | none => exact hxs
        | some a => exact hfs a
  exact hP s hs

def axisShift {d : ℕ} (i₀ : Fin d) (p : Euclidean d) (t : ℝ) : Euclidean d :=
  fun i => p i + if i = i₀ then t else 0

theorem axisShift_injective {d : ℕ} (i₀ : Fin d) (p : Euclidean d) :
    Function.Injective (axisShift i₀ p) := by
  intro t s h
  have hi := congrFun h i₀
  simpa [axisShift] using hi

theorem axisShift_distance {d : ℕ} (i₀ : Fin d) (p : Euclidean d) (t : ℝ) :
    euclideanDistance (axisShift i₀ p t) p = |t| := by
  have hsq : squaredDistance (axisShift i₀ p t) p = t ^ 2 := by
    simp [squaredDistance, axisShift, add_sub_cancel_left, ite_pow]
  rw [euclideanDistance, hsq, Real.sqrt_sq_eq_abs]

theorem euclidean_ball_infinite {d : ℕ} (hd : 0 < d) (p : Euclidean d)
    (τ : ℝ) (hτ : 0 < τ) : {x | euclideanDistance x p < τ}.Infinite := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hi := (Set.Ioo_infinite hτ).image (axisShift_injective i₀ p).injOn
  apply hi.mono
  rintro x ⟨t, ht, rfl⟩
  change euclideanDistance (axisShift i₀ p t) p < τ
  rw [axisShift_distance, abs_of_pos ht.1]
  exact ht.2

theorem exists_distinct_nearby {I : Type u} [Finite I] {d : ℕ} (hd : 0 < d)
    (p : I → Euclidean d) (τ : ℝ) (hτ : 0 < τ) :
    ∃ q : I → Euclidean d, Function.Injective q ∧ ∀ i, euclideanDistance (q i) (p i) < τ :=
  finite_injective_selection (fun i => {x | euclideanDistance x (p i) < τ})
    (fun i => euclidean_ball_infinite hd (p i) τ hτ)

namespace WeightedPointSet

variable {X : Type u}

theorem ofFinset_integral (s : Finset X) : (ofFinset s).IsIntegral := by
  intro x
  by_cases hx : x ∈ s
  · exact ⟨1, by simp only [ofFinset_weight, if_pos hx, Nat.cast_one]⟩
  · exact ⟨0, by simp only [ofFinset_weight, if_neg hx, Nat.cast_zero]⟩

def integralMultiplicity (P : WeightedPointSet X) (hP : P.IsIntegral) (x : P.support) : ℕ :=
  Classical.choose (hP x)

theorem integralMultiplicity_cast (P : WeightedPointSet X) (hP : P.IsIntegral)
    (x : P.support) : (P.integralMultiplicity hP x : ℝ) = P.weight x :=
  (Classical.choose_spec (hP x)).symm

def IntegralIndex (P : WeightedPointSet X) (hP : P.IsIntegral) :=
  (x : P.support) × Fin (P.integralMultiplicity hP x)

instance integralIndexFintype (P : WeightedPointSet X) (hP : P.IsIntegral) :
    Fintype (P.IntegralIndex hP) := inferInstanceAs
      (Fintype ((x : P.support) × Fin (P.integralMultiplicity hP x)))

def integralPoint (P : WeightedPointSet X) (hP : P.IsIntegral) (i : P.IntegralIndex hP) : X :=
  i.1

theorem integral_index_sum (P : WeightedPointSet X) (hP : P.IsIntegral) (f : X → ℝ) :
    (∑ i : P.IntegralIndex hP, f (P.integralPoint hP i)) = P.sum f := by
  change (∑ i : (x : P.support) × Fin (P.integralMultiplicity hP x), f i.1) = P.sum f
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  simp_rw [P.integralMultiplicity_cast hP]
  exact Finset.sum_coe_sort P.support (fun x => P.weight x * f x)

end WeightedPointSet

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem uniform_unconstrainedCost_lower_bound {d : ℕ}
    (P : WeightedPointSet (Euclidean d)) (k : ℕ) (hk : 1 ≤ k)
    (hPk : k < P.supportSize) (z : ℝ) (hz : 0 < z) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → m ≤ k →
      ∀ C : Fin m → Euclidean d, c ≤ unconstrainedCost P z C := by
  classical
  have hPpos : 0 < P.support.card := by
    change k < P.support.card at hPk
    omega
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hPpos
  let V := P.support
  letI : Nonempty V := ⟨⟨p₀, hp₀⟩⟩
  let a : V × V → ℝ := fun xy =>
    if xy.1 = xy.2 then 1 else euclideanDistance (xy.1 : Euclidean d) (xy.2 : Euclidean d)
  let D := finiteMin a
  have hD : 0 < D := by
    apply finiteMin_pos
    intro xy
    by_cases heq : xy.1 = xy.2
    · simp only [a, if_pos heq]; norm_num
    · simp only [a, if_neg heq]
      exact euclideanDistance_pos (fun h => heq (Subtype.ext h))
  let δ := D / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let w := finiteMin (fun x : V => P.weight x)
  have hw : 0 < w := finiteMin_pos _ (fun x => (P.mem_support x).mp x.property)
  refine ⟨w * δ ^ z, mul_pos hw (Real.rpow_pos_of_pos hδ z), ?_⟩
  intro m hm hmk C
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let choose : V → Fin m := fun x => Classical.choose (nearestDistance_attained C x)
  have hchoose (x : V) : euclideanDistance x (C (choose x)) = nearestDistance C x :=
    Classical.choose_spec (nearestDistance_attained C x)
  have hfar : ∃ x : V, δ ≤ nearestDistance C x := by
    by_contra hn
    have hnear (x : V) : nearestDistance C x < δ :=
      lt_of_not_ge (fun hx => hn ⟨x, hx⟩)
    have hinj : Function.Injective choose := by
      intro x y hxy
      by_contra hne
      have hsep : D ≤ euclideanDistance (x : Euclidean d) (y : Euclidean d) := by
        have hh := finiteMin_le a (x, y)
        simpa only [a, if_neg hne] using hh
      have htri : euclideanDistance (x : Euclidean d) (y : Euclidean d) ≤
          nearestDistance C x + nearestDistance C y := by
        calc
          euclideanDistance (x : Euclidean d) (y : Euclidean d) ≤ euclideanDistance x (C (choose x)) +
              euclideanDistance (C (choose x)) y := euclideanDistance_triangle _ _ _
          _ = _ := by
            rw [hchoose x, euclideanDistance_comm (C (choose x)) y, hxy, hchoose y]
      have hthree : 3 * δ = D := by dsimp [δ]; ring
      linarith [hnear x, hnear y]
    have hc := Fintype.card_le_of_injective choose hinj
    have hc' : P.supportSize ≤ m := by
      simpa only [V, WeightedPointSet.supportSize, Fintype.card_coe, Fintype.card_fin] using hc
    omega
  obtain ⟨x, hx⟩ := hfar
  have hweight : w ≤ P.weight x := finiteMin_le _ x
  have hpow : δ ^ z ≤ nearestDistance C x ^ z :=
    Real.rpow_le_rpow (le_of_lt hδ) hx (le_of_lt hz)
  have hterm : w * δ ^ z ≤ P.weight x * nearestDistance C x ^ z :=
    mul_le_mul hweight hpow (Real.rpow_nonneg (le_of_lt hδ) z) (P.nonneg x)
  rw [unconstrainedCost_eq_nearest P z (le_of_lt hz) C]
  apply hterm.trans
  exact Finset.single_le_sum
    (fun y _ => mul_nonneg (P.nonneg y) (Real.rpow_nonneg (nearestDistance_nonneg C y) z)) x.property

theorem euclidean_dimension_pos_of_large_support {d : ℕ}
    (P : WeightedPointSet (Euclidean d)) (k : ℕ) (hk : 1 ≤ k)
    (hPk : k < P.supportSize) : 0 < d := by
  by_contra hn
  have hd : d = 0 := by omega
  subst d
  have hs : P.support.card ≤ 1 := Finset.card_le_one.mpr (fun x _ y _ => Subsingleton.elim x y)
  change k < P.support.card at hPk
  omega

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem integral_distinct_cost_approximation {d : ℕ}
    (P : WeightedPointSet (Euclidean d)) (hP : P.IsIntegral)
    (k : ℕ) (hk : 1 ≤ k) (hPk : k < P.supportSize)
    (z : ℝ) (hz : 1 ≤ z) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset (Euclidean d), (S.card : ℝ) = P.mass ∧
      ∀ m : ℕ, 0 < m → m ≤ k → ∀ C : Fin m → Euclidean d,
        |unconstrainedCost (WeightedPointSet.ofFinset S) z C - unconstrainedCost P z C| ≤
          δ * unconstrainedCost P z C := by
  classical
  have hd := euclidean_dimension_pos_of_large_support P k hk hPk
  obtain ⟨c, hc, hlower⟩ := uniform_unconstrainedCost_lower_bound P k hk hPk z (by linarith)
  let I := P.IntegralIndex hP
  let p : I → Euclidean d := P.integralPoint hP
  let n := Fintype.card I
  let B := powerStabilityConstant z * ((n : ℝ) / c + 1)
  have hCz := powerStabilityConstant_pos z hz
  have hB : 0 < B := by dsimp [B]; positivity
  let τ := min 1 (δ / B)
  have hτ : 0 < τ := lt_min (by norm_num) (div_pos hδ hB)
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hτB : τ * B ≤ δ := (le_div_iff₀ hB).mp (min_le_right _ _)
  obtain ⟨q, hq, hmove⟩ := exists_distinct_nearby hd p τ hτ
  let S := WeightedPointSet.indexedSites q
  have hmass : (S.card : ℝ) = P.mass := by
    rw [WeightedPointSet.indexedSites_card q hq]
    change (Fintype.card I : ℝ) = P.sum (fun _ => 1)
    have hh := P.integral_index_sum hP (fun _ => (1 : ℝ))
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hh
  refine ⟨S, hmass, ?_⟩
  intro m hm hmk C
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hpCost : presentationCost p z C = unconstrainedCost P z C := by
    rw [unconstrainedCost_eq_nearest P z (by linarith) C]
    exact P.integral_index_sum hP (fun x => nearestDistance C x ^ z)
  have hqCost : presentationCost q z C = unconstrainedCost (WeightedPointSet.ofFinset S) z C := by
    rw [unconstrainedCost_eq_nearest _ z (by linarith) C]
    rw [WeightedPointSet.ofIndexed_sum q hq]
    rfl
  have hstab := presentationCost_stability p q z hz τ (le_of_lt hτ) hτ₁
    (fun i => le_of_lt (hmove i)) C
  rw [hpCost, hqCost] at hstab
  have hA : c ≤ unconstrainedCost P z C := hlower m hm hmk C
  have hAnonneg : 0 ≤ unconstrainedCost P z C := le_trans (le_of_lt hc) hA
  have hnle : (n : ℝ) ≤ ((n : ℝ) / c) * unconstrainedCost P z C := by
    have hh := mul_le_mul_of_nonneg_left hA (show 0 ≤ (n : ℝ) / c by positivity)
    simpa only [div_mul_cancel₀ (n : ℝ) (ne_of_gt hc)] using hh
  have hsum : (n : ℝ) + unconstrainedCost P z C ≤
      ((n : ℝ) / c + 1) * unconstrainedCost P z C := by nlinarith only [hnle]
  have hcoef : powerStabilityConstant z * τ * ((n : ℝ) / c + 1) ≤ δ := by
    dsimp only [B] at hτB
    nlinarith only [hτB]
  apply hstab.trans
  calc
    powerStabilityConstant z * τ * ((Fintype.card I : ℝ) + unconstrainedCost P z C) ≤
        powerStabilityConstant z * τ * (((n : ℝ) / c + 1) * unconstrainedCost P z C) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg (le_of_lt hCz) (le_of_lt hτ))
    _ = (powerStabilityConstant z * τ * ((n : ℝ) / c + 1)) * unconstrainedCost P z C := by ring
    _ ≤ δ * unconstrainedCost P z C := mul_le_mul_of_nonneg_right hcoef hAnonneg

theorem unconstrained_coreset_transfer {d : ℕ}
    (P R Q : WeightedPointSet (Euclidean d)) (k : ℕ) (z ε δ ε' : ℝ)
    (hε : 0 ≤ ε) (hbudget : ε + δ + ε * δ ≤ ε')
    (hinput : ∀ m : ℕ, 0 < m → m ≤ k → ∀ C : Fin m → Euclidean d,
      |unconstrainedCost R z C - unconstrainedCost P z C| ≤ δ * unconstrainedCost P z C)
    (hcore : IsUnconstrainedCoreset R Q k z ε) :
    IsUnconstrainedCoreset P Q k z ε' := by
  intro m hm hmk C
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hPnonneg : 0 ≤ unconstrainedCost P z C := ordinaryCost_nonneg P (euclideanCost_nonneg z C)
  have hin := hinput m hm hmk C
  have hc := hcore m hm hmk C
  have hR : unconstrainedCost R z C ≤ (1 + δ) * unconstrainedCost P z C := by
    have hh := (abs_le.mp hin).2
    linarith
  calc
    |unconstrainedCost Q z C - unconstrainedCost P z C| ≤
        |unconstrainedCost Q z C - unconstrainedCost R z C| +
          |unconstrainedCost R z C - unconstrainedCost P z C| := abs_sub_le _ _ _
    _ ≤ ε * unconstrainedCost R z C + δ * unconstrainedCost P z C := add_le_add hc hin
    _ ≤ (ε + δ + ε * δ) * unconstrainedCost P z C := by
      have hh := mul_le_mul_of_nonneg_left hR hε
      nlinarith only [hh]
    _ ≤ ε' * unconstrainedCost P z C := mul_le_mul_of_nonneg_right hbudget hPnonneg

theorem unconstrained_coreset_refl {d : ℕ} (P : WeightedPointSet (Euclidean d))
    (k : ℕ) (z ε : ℝ) (hε : 0 ≤ ε) : IsUnconstrainedCoreset P P k z ε := by
  intro m hm hmk C
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp only [sub_self, abs_zero]
  exact mul_nonneg hε (ordinaryCost_nonneg P (euclideanCost_nonneg z C))

end CapacitatedCoresets
end
end

section
noncomputable section

namespace CapacitatedCoresets

theorem DistinctUnconstrainedHardInstance.mono {k : ℕ} {z ε B b : ℝ}
    (h : DistinctUnconstrainedHardInstance k z ε B) (hb : b ≤ B) :
    DistinctUnconstrainedHardInstance k z ε b := by
  obtain ⟨d, P, hP⟩ := h
  exact ⟨d, P, fun Q hQ => hb.trans (hP Q hQ)⟩

theorem distinct_hard_from_elementary (k : ℕ) (hk : 1 ≤ k) (z ε b : ℝ)
    (hz : 0 < z) (hε : ε < 1) (hb : b ≤ (k : ℝ)) :
    DistinctUnconstrainedHardInstance k z ε b := by
  obtain ⟨d, P, _, hP⟩ := elementary_unconstrained_lower_bound k hk z ε hz hε
  refine ⟨d, P, ?_⟩
  intro Q hQ
  exact hb.trans (by exact_mod_cast hP Q hQ)

theorem multiset_lower_bound_to_distinct (k : ℕ) (hk : 1 ≤ k)
    (z : ℝ) (hz : 1 ≤ z) (ε ε' B : ℝ)
    (hε : 0 ≤ ε) (hε' : ε < ε') (hB : (k : ℝ) < B)
    (hard : MultisetUnconstrainedHardInstance k z ε' B) :
    DistinctUnconstrainedHardInstance k z ε B := by
  obtain ⟨d, P, hP, hhard⟩ := hard
  have hsize : B ≤ (P.supportSize : ℝ) :=
    hhard P (unconstrained_coreset_refl P k z ε' (by linarith))
  have hPk : k < P.supportSize := by exact_mod_cast hB.trans_le hsize
  let δ := (ε' - ε) / (2 * (1 + ε))
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨S, _, hS⟩ := integral_distinct_cost_approximation P hP k hk hPk z hz δ hδ
  have hbudget : ε + δ + ε * δ ≤ ε' := by
    have heq : δ * (1 + ε) = (ε' - ε) / 2 := by
      dsimp only [δ]
      field_simp
      <;> ring
    nlinarith only [heq, hε']
  refine ⟨d, S, ?_⟩
  intro Q hQ
  apply hhard Q
  exact unconstrained_coreset_transfer P (WeightedPointSet.ofFinset S) Q k z ε δ ε'
    hε hbudget hS hQ

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset

namespace CoarseGrid

variable {V I : Type*} [Fintype V] [Fintype I]

def rowScore (x : V → ℝ) (f : I → V → ℝ) : Option I → ℝ
  | none => 0
  | some i => dot x (f i)

def rowChoice (x : V → ℝ) (f : I → V → ℝ) : Option I :=
  Classical.choose (finiteMin_attained (fun i => -rowScore x f i))

theorem rowChoice_max (x : V → ℝ) (f : I → V → ℝ) (i : Option I) :
    rowScore x f i ≤ rowScore x f (rowChoice x f) := by
  have h := Classical.choose_spec (finiteMin_attained (fun i => -rowScore x f i))
  have hl := finiteMin_le (fun i => -rowScore x f i) i
  change -rowScore x f (rowChoice x f) = _ at h
  linarith

theorem row_comparison (x u : V → ℝ) (f : I → V → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hu : normSq u = 1) (hx : dot x u = 0) (hf : ∀ i, normSq (f i) = 1) :
    let C : Option I → V → ℝ := fun i => R • i.elim u f
    finiteMin (fun i => squaredDistance x (C i)) =
      normSq x + R^2 - 2*R*rowScore x f (rowChoice x f) := by
  intro C
  have hcost (i : Option I) : squaredDistance x (C i) =
      normSq x + R^2 - 2*R*rowScore x f i := by
    cases i <;> simp [C,squaredDistance_eq,normSq_smul,dot_smul_right,hu,hx,hf,rowScore] <;> ring
  refine le_antisymm ((finiteMin_le _ (rowChoice x f)).trans_eq (hcost _)) (le_finiteMin _ _ ?_)
  intro i
  rw [hcost]
  linarith only [mul_le_mul_of_nonneg_left (rowChoice_max x f i) (show 0 ≤ 2*R by linarith)]

end CoarseGrid

theorem coarse_grid_counts {z R : ℝ} (hz : 1 ≤ z) (hR : 4 ≤ R) (k : ℕ)
    (hk : 2 ≤ k) (hbudget : 32*R^(z+2) ≤ k) :
    let H := ⌈R^z⌉₊
    let B := ⌊R^2⌋₊
    let q := k/2
    16*(H*B) ≤ k ∧ H*B+q+1 ≤ k ∧
      (k:ℝ)*R^(z+2)/96 ≤ ((H*q*B:ℕ):ℝ)/16 := by
  intro H B q
  have hr : 0 < R := by linarith
  have hp : R^(z+2) = R^z*R^2 := by rw [Real.rpow_add hr, Real.rpow_two]
  have hzp : 1 ≤ R^z := Real.one_le_rpow (by linarith) (by linarith)
  have hsq : 2 ≤ R^2 := by nlinarith [sq_nonneg (R-4)]
  have hH : R^z ≤ H := Nat.le_ceil _
  have hHu : (H:ℝ) ≤ 2*R^z := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hr.le z)
    change (⌈R^z⌉₊:ℝ) ≤ _; linarith
  have hB : (B:ℝ) ≤ R^2 := Nat.floor_le (sq_nonneg R)
  have hBl : R^2/2 ≤ (B:ℝ) := by
    have h := Nat.lt_floor_add_one (R^2)
    change _ ≤ (⌊R^2⌋₊:ℝ); linarith
  have hcap : 16*(H*B) ≤ k := by
    have h := mul_le_mul hHu hB (Nat.cast_nonneg B) (by positivity)
    rw [hp] at hbudget
    exact_mod_cast (show (16:ℝ)*(H*B) ≤ k by linarith)
  have hq : (k:ℝ) ≤ 3*(q:ℝ) := by exact_mod_cast (show k ≤ 3*q by dsimp [q]; omega)
  refine ⟨hcap, by dsimp [q]; omega, ?_⟩
  have h₁ := mul_le_mul hH hBl (by positivity) (Nat.cast_nonneg H)
  have h₂ := mul_le_mul hq h₁ (by positivity) (by positivity)
  push_cast; rw [hp]; linarith only [h₂]

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Real Set

theorem localization_power_gain {α : ℝ} (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, 1/1024 ≤ x → x ≤ y → y ≤ 8 →
      c*(y-x) ≤ y^α-x^α := by
  let m := min ((1/1024:ℝ)^(α-1)) ((8:ℝ)^(α-1))
  have hm : 0 < m := lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨α*m,mul_pos hα hm,fun x y hx hxy hy => ?_⟩
  rcases hxy.eq_or_lt with e | h
  · simp [e]
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x^α)
    (fun x => α*x^(α-1)) h (Real.continuous_rpow_const hα.le).continuousOn
    (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0)))
  have hlow : m ≤ u^(α-1) := by
    rcases le_total 0 (α-1) with hp | hp
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) (hx.trans hu.1.le) hp)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) (hu.2.le.trans hy) hp)
  rw [← (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hα.le) (sub_nonneg.mpr h.le)

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Real Finset

variable {B q N H : ℕ}

def rowVector (i : Fin q) : Euclidean (Fintype.card (Axis B q N)) :=
  toCoordinates (coords 0 0 (spike i 1) 0)

def reserveVector (u : Fin N → ℝ) : Euclidean (Fintype.card (Axis B q N)) :=
  toCoordinates (coords 0 0 0 u)

theorem row_unit (i : Fin q) : normSq (rowVector (B:=B) (N:=N) i) = 1 := by
  rw [rowVector,normSq_toCoordinates]
  simp [coords,normSq,dot,Fintype.sum_sum_type,spike]

theorem reserve_unit (u : Fin N → ℝ) (hu : normSq u=1) :
    normSq (reserveVector (B:=B) (q:=q) u)=1 := by
  rw [reserveVector,normSq_toCoordinates]
  simpa [coords,normSq,dot,Fintype.sum_sum_type] using hu

theorem reserve_block (Q : WeightedPointSet (Euclidean (Fintype.card (Axis B q N))))
    (hQ : Q.supportSize < N) :
    ∃ u : Fin N → ℝ, normSq u = 1 ∧ ∀ x ∈ Q.support, dot x (reserveVector u) = 0 := by
  let v := fun x : Q.support => fun i : Fin N =>
    fromCoordinates (V:=Axis B q N) x.val (.inr (.inr (.inr i)))
  obtain ⟨u,hu,horth⟩ := exists_unit_orthogonal v
    (by simpa [WeightedPointSet.supportSize] using hQ)
  refine ⟨u,hu,fun x hx => ?_⟩
  rw [dot_comm,reserveVector,dot_toCoordinates_left]
  simpa [v,coords,dot,Fintype.sum_sum_type] using horth ⟨x,hx⟩

theorem reserve_origin (T : ℝ) (h : Fin H) (u : Fin N → ℝ) :
    dot (origin (B:=B) (q:=q) T h) (reserveVector u) = 0 := by
  rw [origin,reserveVector,dot_toCoordinates]
  simp [coords,Fintype.sum_sum_type,dot]

theorem squared_translate {V : Type*} [Fintype V] (o x v : V → ℝ) :
    squaredDistance x (o+v) = squaredDistance (x-o) v := by
  rw [squaredDistance_eq_normSq_sub,squaredDistance_eq_normSq_sub]
  congr 1
  abel

def rowCenters (T R : ℝ) (h : Fin H) (u : Fin N → ℝ) (i : Option (Fin q)) :
    Euclidean (Fintype.card (Axis B q N)) :=
  origin T h + R • i.elim (reserveVector u) rowVector

def baseCenters (T R : ℝ) (h : Fin H) (u : Fin N → ℝ) (_ : Unit) :
    Euclidean (Fintype.card (Axis B q N)) := rowCenters T R h u none

def score (x : Euclidean (Fintype.card (Axis B q N))) : ℝ :=
  CoarseGrid.rowScore x rowVector (CoarseGrid.rowChoice x rowVector)

theorem row_gain (T R z : ℝ) (hR : 0 ≤ R) (h : Fin H) (u : Fin N → ℝ) (hu : normSq u=1)
    (x : Euclidean (Fintype.card (Axis B q N))) (hx : dot x (reserveVector u) = 0) :
    let y := x-origin T h
    let L := normSq y+R^2
    labeledDistance (baseCenters T R h u) x^z - labeledDistance (rowCenters T R h u) x^z =
      L^(z/2)-(L-2*R*score y)^(z/2) := by
  intro y L
  have hy : dot y (reserveVector u) = 0 := by
    dsimp only [y]; rw [dot_comm,dot_sub_right,dot_comm _ x,hx,dot_comm _ (origin T h),reserve_origin,sub_zero]
  have hpow {I : Type} [Fintype I] [Nonempty I] (C : I → Euclidean (Fintype.card (Axis B q N))) :
      labeledDistance C x^z=(finiteMin fun i => squaredDistance x (C i))^(z/2) := by
    have h₀ : 0 ≤ labeledDistance C x := le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _)
    rw [← labeled_square,← Real.rpow_natCast_mul h₀]
    congr 1; push_cast; ring
  rw [hpow (baseCenters T R h u),hpow (rowCenters T R h u)]
  have hb : finiteMin (fun i : Unit => squaredDistance x (baseCenters T R h u i)) = L := by
    obtain ⟨i,hi⟩ := finiteMin_attained (fun i : Unit => squaredDistance x (baseCenters T R h u i))
    rw [← hi,baseCenters,rowCenters,squared_translate]
    change squaredDistance y (R • reserveVector u) = L
    rw [squaredDistance_eq,normSq_smul,reserve_unit u hu,dot_smul_right,hy]
    dsimp only [L]; ring
  rw [hb]
  congr 2
  simp only [rowCenters,squared_translate]
  exact CoarseGrid.row_comparison y (reserveVector u) rowVector hR (reserve_unit u hu) hy row_unit

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Real Finset

theorem choose_copy {X : Type*} {H : ℕ} [NeZero H] (s : Finset X) (wh : X → Fin H)
    (movement bad : X → ℝ) (hm₀ : ∀ x, 0 ≤ movement x) (hb₀ : ∀ x, 0 ≤ bad x)
    {M E D : ℝ} (hM : 0 < M) (hE : 0 < E) (hD : 0 < D)
    (hs : (s.card:ℝ) ≤ H*M/16) (hm : ∑ x ∈ s, movement x ≤ H*E)
    (hb : ∑ x ∈ s, bad x ≤ H*D) :
    ∃ h : Fin H, let t := s.filter (fun x => wh x=h)
      (t.card:ℝ) ≤ M/2 ∧ (∑ x ∈ t, movement x) ≤ 4*E ∧ (∑ x ∈ t, bad x) ≤ 4*D := by
  classical
  let t := fun h : Fin H => s.filter (fun x => wh x=h)
  apply coarse_select_sparse_copy (fun h => ((t h).card:ℝ)) (fun h => ∑ x ∈ t h, movement x)
    (fun h => ∑ x ∈ t h, bad x) hM hE hD (fun _ => Nat.cast_nonneg _)
    (fun _ => sum_nonneg (fun x _ => hm₀ x)) (fun _ => sum_nonneg (fun x _ => hb₀ x))
  · have hh := sum_fiberwise s wh (fun _ => (1:ℝ))
    simp only [sum_const, smul_eq_mul, nsmul_eq_mul,mul_one] at hh
    simpa only [t,hh,Fintype.card_fin] using hs
  · simpa only [t,sum_fiberwise,Fintype.card_fin] using hm
  · simpa only [t,sum_fiberwise,Fintype.card_fin] using hb

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem average_equiv {S T : Type*} [Fintype S] [Fintype T]
    (e : S ≃ T) (f : T → ℝ) : average (fun s => f (e s)) = average f := by
  unfold average
  rw [e.sum_comp f, Fintype.card_congr e]

theorem cellHardness_on_sites {X : Type} {r m₀ : ℕ}
    {α ell c₀ Wmax η : ℝ} {S : Euclidean (r + 1) → ℝ}
    (hard : CellHardness r α ell c₀ Wmax η m₀ S)
    (Q : WeightedPointSet X) (sites : Finset X)
    (β : X → ℝ) (u : X → Euclidean (r + 1))
    (hcount : sites.card ≤ m₀) (hmass : (∑ y ∈ sites, Q.weight y) ≤ Wmax)
    (hadmissible : ∀ y ∈ sites, CellAdmissible r ell c₀ (β y) (u y)) :
    η < average (fun θ : PatternIndex r =>
      |(∑ y ∈ sites, Q.weight y * evenKernel α ell (β y) (u y) (cubeRep r θ)) - S (cubeRep r θ)|) := by
  have hcard : Fintype.card sites ≤ m₀ := by simpa using hcount
  have hmass' : (∑ y : sites, Q.weight y) ≤ Wmax := by
    calc
      (∑ y : sites, Q.weight y) = ∑ y ∈ sites, Q.weight y :=
        Finset.sum_coe_sort sites Q.weight
      _ ≤ Wmax := hmass
  have h := hard (↥sites) hcard (fun y => Q.weight y) (fun y => β y) (fun y => u y)
    (fun y => Q.nonneg y) hmass' (fun y => hadmissible y y.property)
  have hsum (θ : PatternIndex r) :
      (∑ y : sites, Q.weight y * evenKernel α ell (β y) (u y) (cubeRep r θ)) =
        ∑ y ∈ sites, Q.weight y * evenKernel α ell (β y) (u y) (cubeRep r θ) :=
    Finset.sum_coe_sort sites (fun y => Q.weight y * evenKernel α ell (β y) (u y) (cubeRep r θ))
  change η < average (fun θ : PatternIndex r =>
    |(∑ y : sites, Q.weight y * evenKernel α ell (β y) (u y) (cubeRep r θ)) - S (cubeRep r θ)|) at h
  simpa only [hsum] using h

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Finset
attribute [local instance] Classical.decEq

private theorem mean_product {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    average (fun p : A × B => f p.1*g p.2) = average f*average g := by
  simp only [average,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← mul_sum,← sum_mul]
  ring

private theorem mean_coordinate {I : Type*} [Fintype I] (j : I) (f : Fin 4 → ℝ) :
    average (fun ξ : I → Fin 4 => f (ξ j)) = average f := by
  classical
  let G := {i : I // i ≠ j} → Fin 4
  let e := Equiv.funSplitAt j (Fin 4)
  calc
    _ = average (fun p : Fin 4 × G => f p.1*1) := by
      simpa [e] using average_equiv e (fun p => f p.1*1)
    _ = _ := by rw [mean_product f (fun _ : G => 1),average_const,mul_one]

private theorem mean_two_coords {I : Type*} [Fintype I] (j l : I) (hne : l ≠ j)
    (f g : Fin 4 → ℝ) :
    average (fun ξ : I → Fin 4 => f (ξ j)*g (ξ l)) = average f*average g := by
  classical
  let G := {i : I // i ≠ j} → Fin 4
  let e := Equiv.funSplitAt j (Fin 4)
  let b : {i : I // i ≠ j} := ⟨l,hne⟩
  calc
    _ = average (fun p : Fin 4 × G => f p.1*g (p.2 b)) := average_equiv e _
    _ = _ := by
      rw [mean_product f (fun ξ : G => g (ξ b))]
      congr 1
      convert mean_coordinate b g using 2

def quarterFlip (j : Fin 4) : ℝ := if j=0 then -1 else 1

private def pickFlip (s : Bool) (j : Fin 4) : ℝ :=
  if s then (if j=0 then 0 else 1/3) else (if j=0 then 1 else 0)

private theorem pick_bounds (s : Bool) (j : Fin 4) : 0 ≤ pickFlip s j ∧ pickFlip s j ≤ 1 := by
  cases s <;> by_cases h : j=0 <;> norm_num [pickFlip,h]

private theorem flip_moments (s : Bool) :
    average quarterFlip = 1/2 ∧
    average (fun i => pickFlip s i*quarterFlip i*quarterFlip i) = 1/4 ∧
    average (fun i => pickFlip s i*quarterFlip i) = (if s then 1/4 else -1/4) := by
  have h₂ : (2:Fin 4) ≠ 0 := by decide
  have h₃ : (3:Fin 4) ≠ 0 := by decide
  cases s <;> norm_num [average,Fin.sum_univ_four,quarterFlip,pickFlip,h₂,h₃]

private theorem mean_mul_const {A : Type*} [Fintype A] (f : A → ℝ) (r : ℝ) :
    average (fun a => f a*r) = average f*r := by
  simp only [average,← sum_mul]; ring

private theorem column_flip_lower {B : Type*} [Fintype B] (j : B) (a : B → ℝ) :
    |∑ l, a l| ≤ 8*average (fun ξ : B → Fin 4 =>
      max (∑ l, quarterFlip (ξ j)*quarterFlip (ξ l)*a l) 0) + 3*|a j| := by
  classical
  let X := ∑ l ∈ univ.erase j, a l
  let s := decide (0 ≤ X)
  let S := fun ξ : B → Fin 4 => ∑ l, quarterFlip (ξ j)*quarterFlip (ξ l)*a l
  let E := average (fun ξ => max (S ξ) 0)
  have H : average (fun ξ => pickFlip s (ξ j)*S ξ) ≤ E := by
    apply average_mono
    intro ξ
    obtain ⟨hw,hw'⟩ := pick_bounds s (ξ j)
    rcases le_total (S ξ) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hw h).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left h hw').trans (le_max_left _ _)
  let g := fun l (ξ : B → Fin 4) => (pickFlip s (ξ j)*quarterFlip (ξ j)*quarterFlip (ξ l))*a l
  have heq (ξ) : pickFlip s (ξ j)*S ξ = ∑ l, g l ξ := by
    dsimp only [S,g]; rw [mul_sum]; apply sum_congr rfl; intro l _; ring
  simp_rw [heq,average_sum] at H
  have hj : average (g j) = 1/4*a j := by
    rw [show average (g j) = _ from mean_mul_const _ (a j),mean_coordinate j (fun i => pickFlip s i*quarterFlip i*quarterFlip i), (flip_moments s).2.1]
  have hl (l) (hl : l ≠ j) : average (g l) = (if s then 1/8 else -1/8)*a l := by
    dsimp only [g]; rw [mean_mul_const,mean_two_coords j l hl (fun t => pickFlip s t*quarterFlip t) quarterFlip,
      (flip_moments s).2.2,(flip_moments s).1]
    cases s <;> norm_num <;> ring
  rw [← sum_erase_add _ _ (mem_univ j),hj] at H
  have hsum : (∑ l ∈ univ.erase j, average (g l)) = (if s then 1/8 else -1/8)*X := by
    dsimp only [X]; rw [mul_sum]; apply sum_congr rfl; intro l hl'; exact hl l (mem_erase.mp hl').1
  rw [hsum] at H
  have htotal : (∑ l, a l) = X + a j := (sum_erase_add _ _ (mem_univ j)).symm
  apply (show |∑ l, a l| ≤ |X|+|a j| by rw [htotal]; exact abs_add_le _ _).trans
  change _ ≤ 8*E+3*|a j|
  by_cases hx : 0 ≤ X
  · simp only [s,decide_eq_true hx,if_true] at H
    rw [abs_of_nonneg hx]; linarith [neg_abs_le (a j)]
  · simp [s,hx] at H
    rw [abs_of_neg (lt_of_not_ge hx)]; linarith [neg_abs_le (a j)]

theorem column_flatness {Y B : Type*} [Fintype B] (sites : Finset Y)
    (w : Y → ℝ) (hw : ∀ y ∈ sites, 0 ≤ w y) (j : Y → B) (a : Y → B → ℝ)
    {E D : ℝ} (hdiag : ∑ y ∈ sites, w y*|a y (j y)| ≤ D)
    (htest : ∀ ξ : B → Fin 4, ∑ y ∈ sites, w y*
      max (∑ l, quarterFlip (ξ (j y))*quarterFlip (ξ l)*a y l) 0 ≤ E) :
    ∑ y ∈ sites, w y*|∑ l, a y l| ≤ 8*E+3*D := by
  classical
  let F := fun y (ξ : B → Fin 4) => max (∑ l, quarterFlip (ξ (j y))*quarterFlip (ξ l)*a y l) 0
  have hmean := average_mono htest
  rw [average_const] at hmean
  have heq : ∑ y ∈ sites, w y*average (F y) = average (fun ξ => ∑ y ∈ sites, w y*F y ξ) := by
    simp only [average, ← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
  have hbound : ∑ y ∈ sites, w y*|∑ l, a y l| ≤
      8*(∑ y ∈ sites, w y*average (F y))+3*∑ y ∈ sites, w y*|a y (j y)| := by
    rw [mul_sum,mul_sum,← sum_add_distrib]; apply sum_le_sum
    intro y hy
    have h := mul_le_mul_of_nonneg_left (column_flip_lower (j y) (a y)) (hw y hy)
    dsimp only [F]; linarith only [h]
  rw [heq] at hbound
  linarith only [hbound,hdiag,hmean]

end CapacitatedCoresets
end
end

section
noncomputable section

namespace CapacitatedCoresets

theorem theorem11_1_distinct_of_multiset
    (multi : Theorem11_1MultisetStatement) : Theorem11_1Statement := by
  intro z hz
  obtain ⟨c, hc, p, hhard⟩ := multi z hz
  let c' := min (c * (2 : ℝ) ^ (-(z + 2))) ((4 : ℝ) ^ (-(z + 2)))
  have hc' : 0 < c' := lt_min
    (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _))
    (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨c', hc', p, ?_⟩
  intro k hk ε hε hε₁
  have hk₁ : 1 ≤ k := by omega
  have hz₀ : 0 < z := by linarith
  let R := logLower c' p k ε (unconstrainedRate z k ε)
  by_cases hsmall : ε < 1 / 4
  · let B := logLower c p k (2 * ε) (unconstrainedRate z k (2 * ε))
    have hRB : R ≤ B := by
      exact (logLower_mono_constant k p ε (unconstrainedRate z k ε) c'
        (c * (2 : ℝ) ^ (-(z + 2)))
        (le_of_lt (logScale_pos k hk₁ ε hε (by linarith)))
        (unconstrainedRate_nonneg z k ε (le_of_lt hε)) (min_le_left _ _)).trans
        (logLower_double_precision z hz k p hk ε c hε hsmall (le_of_lt hc))
    by_cases hB : B ≤ (k : ℝ)
    · exact distinct_hard_from_elementary k hk₁ z ε R hz₀ hε₁ (hRB.trans hB)
    · have hm : MultisetUnconstrainedHardInstance k z (2 * ε) B :=
        hhard k hk (2 * ε) (by positivity) (by linarith)
      exact (multiset_lower_bound_to_distinct k hk₁ z hz ε (2 * ε) B
        (le_of_lt hε) (by linarith) (lt_of_not_ge hB) hm).mono hRB
  · apply distinct_hard_from_elementary k hk₁ z ε R hz₀ hε₁
    exact logLower_coarse_le_k z hz k p hk₁ ε c' (le_of_not_gt hsmall)
      (le_of_lt hε₁) (le_of_lt hc') (min_le_right _ _)

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Finset Real

theorem count_retained {X : Type} {I J : Type} [Fintype I] [Fintype J]
    {r m : ℕ} {α R c W η E : ℝ} (Q : WeightedPointSet X) (t : Finset X) (label : X → I × J)
    (β : X → ℝ) (u : X → Euclidean (r+1)) (S : Euclidean (r+1) → ℝ) (hS : ∀ v, S (-v)=S v)
    (hhard : CellHardness r α R c W η m S) (hw : ∑ x ∈ t, Q.weight x ≤ W)
    (hA : ∀ x ∈ t, CellAdmissible r R c (β x) (u x))
    (hη : 0<η) (hE : 2*E ≤ (Fintype.card (I × J):ℝ)*η/2)
    (ht : ∀ (σ : I → J → Bool) (v : I → Euclidean (r+1)), (∀ i, normSq (v i)=1) →
      |(∑ x ∈ t, Q.weight x*(if σ (label x).1 (label x).2 then positiveKernel α R (β x) (u x) (v (label x).1) else 0))-
        ∑ i, ∑ j, if σ i j then S (v i) else 0| ≤ E) :
    (Fintype.card (I × J):ℝ)*m/2 ≤ t.card := by
  classical
  let sites := fun p : I × J => t.filter (fun x => label x=p)
  let P := fun p : I × J => fun v => ∑ x ∈ sites p, Q.weight x*positiveKernel α R (β x) (u x) v
  let V := fun p : I × J => fun v => ∑ x ∈ sites p, Q.weight x*evenKernel α R (β x) (u x) v
  have hev (p) (v) : (P p v+P p (-v))/2=V p v := by
    dsimp only [P,V]; rw [← sum_add_distrib,sum_div]; apply sum_congr rfl; intro x _
    rw [← mul_add,mul_div_assoc,kernel_evenization]
  have he := selected_to_even_error_sum (fun i j => P (i,j)) S hS (cubeRep r) (cubeRep_normSq r) E (by
    intro v hv a
    let σ := fun i j => decide (j ∈ a i)
    have hh := ht σ v hv
    let F := fun x => Q.weight x*(if σ (label x).1 (label x).2 then positiveKernel α R (β x) (u x) (v (label x).1) else 0)
    have hf (p : I × J) : (∑ x ∈ sites p, F x)=if p.2∈a p.1 then P p (v p.1) else 0 := by
      split_ifs with h
      · apply sum_congr rfl; intro x hx; simp only [F,(mem_filter.mp hx).2,σ,decide_eq_true_eq,if_pos h]
      · apply sum_eq_zero; intro x hx; simp only [F,(mem_filter.mp hx).2,σ,decide_eq_true_eq,if_neg h,mul_zero]
    have hsum := sum_fiberwise t label F
    change (∑ p, ∑ x ∈ sites p, F x)=_ at hsum
    simp_rw [hf] at hsum
    rw [Fintype.sum_prod_type] at hsum
    change |(∑ x ∈ t, F x)-_| ≤ E at hh
    rw [← hsum] at hh
    simpa [σ,sum_sub_distrib,sum_filter] using hh)
  simp_rw [hev] at he
  let e := fun p : I × J => average (fun a : PatternIndex r => |V p (cubeRep r a)-S (cubeRep r a)|)
  have he' : ∑ p, e p ≤ (Fintype.card (I × J):ℝ)*η/2 := by
    rw [Fintype.sum_prod_type]; exact he.trans hE
  have h := count_cells_from_error (fun p => (sites p).card) e m η hη
    (fun _ => average_nonneg (fun _ => abs_nonneg _))
    (fun p hp => (cellHardness_on_sites hhard Q (sites p) β u hp
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => Q.nonneg x)).trans hw)
      (fun x hx => hA x (mem_filter.mp hx).1)).le) he'
  have hcard := sum_fiberwise t label (fun _ => (1:ℝ))
  simpa [sites] using h.trans_eq (by simpa only [sum_const,nsmul_eq_mul,mul_one] using hcard)

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem rat_den_mul_cast_nonneg (q : ℚ) (hq : 0 ≤ q) :
    (q.den : ℝ) * (q : ℝ) = (q.num.toNat : ℝ) := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hcast : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  rw [hcast, Rat.cast_def]
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  field_simp

theorem finite_rational_integral_scale {I : Type*} [Fintype I]
    (w : I → ℚ) (hw : ∀ i, 0 ≤ w i) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ m : ℕ, (D : ℝ) * (w i : ℝ) = (m : ℝ) := by
  let D := ∏ i, (w i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (w i).den_pos)
  refine ⟨D, hD, ?_⟩
  intro i
  have hdiv : (w i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨a, ha⟩ := hdiv
  refine ⟨a * (w i).num.toNat, ?_⟩
  calc
    (D : ℝ) * (w i : ℝ) = (a : ℝ) * (((w i).den : ℝ) * (w i : ℝ)) := by
      rw [ha, Nat.cast_mul]
      ring
    _ = (a : ℝ) * ((w i).num.toNat : ℝ) := by rw [rat_den_mul_cast_nonneg (w i) (hw i)]
    _ = _ := by rw [Nat.cast_mul]

theorem rational_pattern_multiplicities {I : Type*} [Fintype I]
    (w : I → ℚ) (hw : ∀ i, 0 ≤ w i) (N : ℕ) (hN : 0 < N) (lower : ℝ) :
    ∃ W₀ : ℕ, 0 < W₀ ∧ lower ≤ (W₀ : ℝ) ∧ ∃ m : I → ℕ,
      ∀ i, (m i : ℝ) = (W₀ : ℝ) * (w i : ℝ) / (2 * (N : ℝ)) := by
  obtain ⟨D, hD, hmult⟩ := finite_rational_integral_scale w hw
  let m₀ : I → ℕ := fun i => Classical.choose (hmult i)
  have hm₀ (i : I) : (D : ℝ) * (w i : ℝ) = (m₀ i : ℝ) := Classical.choose_spec (hmult i)
  obtain ⟨T, hT⟩ := exists_nat_gt lower
  let W₀ := 2 * N * D * (T + 1)
  have hW : 0 < W₀ := by dsimp [W₀]; positivity
  have hlarge : lower ≤ (W₀ : ℝ) := by
    have hh : T + 1 ≤ W₀ := Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 * N * D)
    have hh' : (T : ℝ) + 1 ≤ W₀ := by exact_mod_cast hh
    linarith
  refine ⟨W₀, hW, hlarge, fun i => m₀ i * (T + 1), ?_⟩
  intro i
  calc
    ((m₀ i * (T + 1) : ℕ) : ℝ) = ((T : ℝ) + 1) * ((D : ℝ) * (w i : ℝ)) := by
      rw [hm₀ i, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ = (W₀ : ℝ) * (w i : ℝ) / (2 * (N : ℝ)) := by
      dsimp only [W₀]
      push_cast
      field_simp
      <;> ring

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets.WeightedPointSet
open Finset

variable {I X : Type*} [Fintype I]

def ofWeightedFamily (p : I → X) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) : WeightedPointSet X := by
  classical
  let wt := fun x : X => ∑ i, if p i=x then w i else 0
  refine ⟨Finsupp.onFinset (indexedSites p) wt ?_,?_⟩
  · intro x hx
    by_contra hn
    have h : ∀ i, p i ≠ x := fun i he => hn ((mem_indexedSites p x).mpr ⟨i,he⟩)
    exact hx (by simp [wt,h])
  · intro x
    change 0 ≤ ∑ i, if p i=x then w i else 0
    exact Finset.sum_nonneg (fun i _ => by split <;> first | exact hw i | exact le_rfl)

theorem weighted_family_support (p : I → X) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (ofWeightedFamily p w hw).support ⊆ indexedSites p := by
  classical
  intro x hx
  by_contra hn
  have h : ∀ i, p i ≠ x := fun i he => hn ((mem_indexedSites p x).mpr ⟨i,he⟩)
  have hh := (mem_support _ _).mp hx
  change 0 < ∑ i, if p i=x then w i else 0 at hh
  simp [h] at hh

theorem weighted_family_sum (p : I → X) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (f : X → ℝ) :
    (ofWeightedFamily p w hw).sum f=∑ i, w i*f (p i) := by
  classical
  rw [sum_over_superset _ _ (weighted_family_support p w hw)]
  change (∑ x ∈ indexedSites p, (∑ i, if p i=x then w i else 0)*f x) = _
  simp_rw [sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_eq_single (p i)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · intro hn; exact (hn ((mem_indexedSites p _).mpr ⟨i,rfl⟩)).elim

theorem integral_family (p : I → X) (m : I → ℕ) :
    (ofWeightedFamily p (fun i => (m i:ℝ)) (fun _ => Nat.cast_nonneg _)).IsIntegral := by
  classical
  intro x
  refine ⟨∑ i, if p i=x then m i else 0,?_⟩
  change (∑ i, if p i=x then (m i:ℝ) else 0) = _
  push_cast
  apply sum_congr rfl
  intro i _; split <;> simp_all

def rescale (c : ℝ) (hc : 0 ≤ c) (Q : WeightedPointSet X) : WeightedPointSet X :=
  ⟨c • Q.weight,fun x => mul_nonneg hc (Q.nonneg x)⟩

theorem rescale_support (c : ℝ) (hc : 0 < c) (Q : WeightedPointSet X) :
    (rescale c hc.le Q).support=Q.support := by
  ext x
  simp only [mem_support]
  change 0 < c*Q.weight x ↔ _
  exact mul_pos_iff_of_pos_left hc

theorem rescale_sum (c : ℝ) (hc : 0 < c) (Q : WeightedPointSet X) (f : X → ℝ) :
    (rescale c hc.le Q).sum f = c*Q.sum f := by
  unfold sum
  rw [rescale_support c hc Q,mul_sum]
  apply sum_congr rfl
  intro x _
  change c*Q.weight x*f x=c*(Q.weight x*f x); ring

end CapacitatedCoresets.WeightedPointSet
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset
open CoarseInput (coords origin anchor anchorQuery)

abbrev Inner (f d : ℕ) := Fintype.card (Fin f ⊕ Fin d)
abbrev Space (B f d N : ℕ) := CoarseInput.Ambient B (Inner f d) N
abbrev Labels (H q B r : ℕ) := Fin H × Fin q × Fin B × PatternIndex r × Bool
def blocks {B f d N : ℕ} (t : ℝ) (E : Euclidean B) (F : Euclidean f) (U : Euclidean d)
    (W : Euclidean N) : Space B f d N :=
  toCoordinates (coords t E (toCoordinates (Sum.elim F U)) W)

theorem blocks_square {B f d N : ℕ} (t t' : ℝ) (e e' : Euclidean B)
    (v v' : Euclidean f) (u u' : Euclidean d) (w w' : Euclidean N) :
    squaredDistance (blocks t e v u w) (blocks t' e' v' u' w') =
      (t-t')^2+squaredDistance e e'+squaredDistance v v'+squaredDistance u u'+squaredDistance w w' := by
  unfold blocks; rw [squaredDistance_toCoordinates]
  have h : ∀ (a b : ℝ) (c c' : Euclidean B) (y y' : Euclidean (Inner f d)) (z z' : Euclidean N),
      squaredDistance (coords a c y z) (coords b c' y' z') =
      (a-b)^2+squaredDistance c c'+squaredDistance y y'+squaredDistance z z' := by
    intros; simp [squaredDistance,coords,Fintype.sum_sum_type]; ring
  rw [h,squaredDistance_toCoordinates]
  simp [squaredDistance,Fintype.sum_sum_type]; ring

def orient (δ : ℝ) (b : Bool) := if b then δ else -δ

def point {H q B r f N : ℕ} (T R δ : ℝ) (rows : Fin q → Euclidean f) (a : Labels H q B r) :
    Space B f (r+1) N :=
  blocks (T*a.1) (spike a.2.2.1 R) (rows a.2.1) (orient δ a.2.2.2.2 • cubeRep r a.2.2.2.1) 0

theorem anchor_blocks {H B f d N : ℕ} (T R : ℝ) (h : Fin H) (j : Fin B) :
    anchor (q:=Inner f d) (N:=N) T R h j =
      blocks (f:=f) (d:=d) (T*h) (spike j R) 0 0 0 := by
  unfold anchor blocks
  congr 2
  funext i
  change (0:ℝ) = Sum.elim (0 : Euclidean f) (0 : Euclidean d) ((Fintype.equivFin (Fin f ⊕ Fin d)).symm i)
  cases (Fintype.equivFin (Fin f ⊕ Fin d)).symm i <;> rfl

theorem shell_square {H q B r f N : ℕ} (T R δ : ℝ) (rows : Fin q → Euclidean f)
    (hrows : ∀ i, normSq (rows i)=1) (a : Labels H q B r) (h : Fin H) (j : Fin B) :
    squaredDistance (point (N:=N) T R δ rows a) (anchor T R h j) =
      (T*(a.1:ℝ)-T*(h:ℝ))^2+squaredDistance (spike a.2.2.1 R) (spike j R)+(1+δ^2) := by
  rw [point,anchor_blocks (f:=f) (d:=r+1),blocks_square]
  simp only [squaredDistance_eq_normSq_sub,sub_zero,sub_self,normSq_smul,cubeRep_normSq,hrows,mul_one]
  have hnorm : normSq (0:Euclidean N)=0 := by simp [normSq,dot]
  rw [hnorm]
  cases a.2.2.2.2 <;> simp [orient] <;> ring

theorem shell {H q B r f N : ℕ} [NeZero H] [NeZero B] (T R δ : ℝ) (rows : Fin q → Euclidean f)
    (hrows : ∀ i, normSq (rows i)=1) (a : Labels H q B r) :
    nearestDistance (anchorQuery (H:=H) T R) (point (N:=N) T R δ rows a)=sqrt (1+δ^2) := by
  let x := point (N:=N) T R δ rows a
  let e := Fintype.equivFin (Fin H × Fin B)
  have hdist (l : Fin H × Fin B) : euclideanDistance x (anchor T R l.1 l.2) =
      sqrt ((T*(a.1:ℝ)-T*(l.1:ℝ))^2+squaredDistance (spike a.2.2.1 R) (spike l.2 R)+(1+δ^2)) := by
    rw [euclideanDistance,shell_square _ _ _ _ hrows]
  apply le_antisymm
  · apply (nearestDistance_le _ _ (e (a.1,a.2.2.1))).trans
    have he : anchorQuery (q:=Inner f (r+1)) (N:=N) T R (e (a.1,a.2.2.1)) = anchor T R a.1 a.2.2.1 :=
      by simp [anchorQuery,e]
    rw [he]
    simpa [squaredDistance] using (hdist (a.1,a.2.2.1)).le
  · apply le_finiteMin
    intro i
    let l := e.symm i
    change _ ≤ euclideanDistance x (anchor T R l.1 l.2)
    rw [hdist l]
    apply Real.sqrt_le_sqrt; linarith [sq_nonneg (T*(a.1:ℝ)-T*(l.1:ℝ)),squaredDistance_nonneg (spike a.2.2.1 R) (spike l.2 R)]

def input {H q B r f N : ℕ} (T R δ : ℝ) (rows : Fin q → Euclidean f) (m : PatternIndex r → ℕ) :=
  WeightedPointSet.ofWeightedFamily (point (H:=H) (B:=B) (N:=N) T R δ rows)
    (fun a : Labels H q B r => (m a.2.2.2.1:ℝ)) (fun _ => Nat.cast_nonneg _)

theorem integral {H q B r f N : ℕ} (T R δ : ℝ) (rows : Fin q → Euclidean f) (m : PatternIndex r → ℕ) :
    (input (H:=H) (B:=B) (N:=N) T R δ rows m).IsIntegral :=
  WeightedPointSet.integral_family _ _

theorem realize_weights {r : ℕ} (w : PatternIndex r → ℚ) (hw : ∀ a, 0 ≤ w a) :
    ∃ μ : ℕ, 0 < μ ∧ ∃ m : PatternIndex r → ℕ, ∀ a, (m a:ℝ)=μ*(w a:ℝ)/2 := by
  obtain ⟨μ,hμ,_,m,hm⟩ := rational_pattern_multiplicities w hw 1 (by decide) 0
  refine ⟨μ,hμ,m,fun a => ?_⟩
  simpa using hm a

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset

def signVec {B : ℕ} (σ : Fin B → Bool) : Euclidean B := fun j => cubeSign (σ j)

theorem sign_norm {B : ℕ} (σ : Fin B → Bool) : normSq (signVec σ) = B := by
  simp [normSq,dot,signVec,← sq,cubeSign_sq]

def gammaSq (B : ℕ) (R s : ℝ) := 2*R^2+B*s^2-2*R*(1+s)

def base {H B f d N : ℕ} (T R s : ℝ) (h : Fin H) (w : Euclidean N) (_ : Unit) :
    Space B f d N := blocks (T*h) 0 0 0 (sqrt (gammaSq B R s) • w)

def measuring {H q B f d N : ℕ} (T R s : ℝ) (h : Fin H) (rows : Fin q → Euclidean f)
    (w : Euclidean N) (σ : Fin q → Fin B → Bool) (dirs : Fin q → Euclidean d) :
    Option (Fin q) → Space B f d N
  | none => base T R s h w ()
  | some i => blocks (T*h) (s • signVec (σ i)) (R • rows i) (R • dirs i) 0

def affine {B f d : ℕ} (R s : ℝ) (E : Euclidean B) (F : Euclidean f) (U : Euclidean d)
    (row : Euclidean f) (σ : Fin B → Bool) (v : Euclidean d) :=
  2*s*dot E (signVec σ)+2*R*dot F row+2*R*dot U v-2*R*(1+s)

theorem base_square {H B f d N : ℕ} (T R s : ℝ) (h : Fin H) (w : Euclidean N)
    (hw : normSq w=1) (hΓ : 0 ≤ gammaSq B R s) (t : ℝ) (e : Euclidean B) (v : Euclidean f)
    (u : Euclidean d) (a : Euclidean N) (ha : dot a w=0) :
    squaredDistance (blocks t e v u a) (base T R s h w ()) =
      (t-T*h)^2+normSq e+normSq v+normSq u+normSq a+gammaSq B R s := by
  rw [base,blocks_square,squaredDistance_eq a]
  simp only [squaredDistance_eq_normSq_sub,sub_zero,normSq_smul,dot_smul_right,ha,hw,
    Real.sq_sqrt hΓ,mul_one,mul_zero,sub_zero]
  ring

theorem measuring_square {H q B f d N : ℕ} (T R s : ℝ) (h : Fin H) (rows : Fin q → Euclidean f)
    (w : Euclidean N) (σ : Fin q → Fin B → Bool) (dirs : Fin q → Euclidean d) (i : Fin q)
    (hrow : normSq (rows i)=1) (hv : normSq (dirs i)=1) (hw : normSq w=1) (hΓ : 0 ≤ gammaSq B R s)
    (t : ℝ) (e : Euclidean B) (v : Euclidean f) (u : Euclidean d) (a : Euclidean N) (ha : dot a w=0) :
    squaredDistance (blocks t e v u a) (measuring T R s h rows w σ dirs (some i)) =
      squaredDistance (blocks t e v u a) (base T R s h w ()) - affine R s e v u (rows i) (σ i) (dirs i) := by
  rw [base_square T R s h w hw hΓ _ _ _ _ _ ha,measuring,blocks_square]
  rw [squaredDistance_eq_normSq_sub a,sub_zero]
  simp only [squaredDistance_eq,normSq_smul,sign_norm,hrow,hv,dot_smul_right,mul_one,affine,gammaSq]
  ring

theorem point_affine {B q r f : ℕ} (R s δ : ℝ) (rows : Fin q → Euclidean f)
    (σ : Fin q → Fin B → Bool) (dirs : Fin q → Euclidean (r+1)) (i l : Fin q) (j : Fin B)
    (p : PatternIndex r) (b : Bool) :
    affine R s (spike j R) (rows i) (orient δ b • cubeRep r p) (rows l) (σ l) (dirs l) =
      2*R*(s*cubeSign (σ l j)+dot (rows i) (rows l)+orient δ b*dot (cubeRep r p) (dirs l)-(1+s)) := by
  rw [affine,dot_comm (spike j R),dot_spike_right,dot_smul_left]
  dsimp only [signVec]; ring

theorem input_score_max {B q r f : ℕ} (R s δ : ℝ) (hR : 0 ≤ R) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hδs : δ ≤ 2*s) (hδ' : δ ≤ 1/2) (rows : Fin q → Euclidean f)
    (hrows : ∀ i, normSq (rows i)=1) (hsep : ∀ i l, i≠l → dot (rows i) (rows l) ≤ 1/2)
    (σ : Fin q → Fin B → Bool) (dirs : Fin q → Euclidean (r+1)) (hv : ∀ i, normSq (dirs i)=1)
    (i : Fin q) (j : Fin B) (p : PatternIndex r) (b : Bool) :
    let sc := fun l => affine R s (spike j R) (rows i) (orient δ b • cubeRep r p) (rows l) (σ l) (dirs l)
    let gain := if σ i j then 2*R*max (orient δ b*dot (cubeRep r p) (dirs i)) 0 else 0
    max 0 (sc i) = gain ∧ ∀ l, l≠i → sc l ≤ 0 := by
  intro sc gain
  have H (l : Fin q) : |dot (cubeRep r p) (dirs l)| ≤ 1 := by
    have ht := measurement_dot_bound (cubeRep r p) (dirs l) zero_le_one zero_le_one
      (by simp [cubeRep_normSq]) (by simp [hv])
    simpa using ht
  have hcloud (l : Fin q) : orient δ b*dot (cubeRep r p) (dirs l) ≤ δ := by
    cases b <;> simp only [orient,Bool.false_eq_true,if_false,if_true]
    · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (H l)).1 hδ]
    · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (H l)).2 hδ]
  have he := point_affine R s δ rows σ dirs i i j p b
  change sc i = _ at he
  constructor
  · rw [he,show dot (rows i) (rows i)=1 from hrows i]
    dsimp only [gain]
    cases hsign : σ i j <;> simp only [cubeSign,Bool.false_eq_true,if_false,if_true]
    · rw [max_eq_left]; apply mul_nonpos_of_nonneg_of_nonpos (by linarith); linarith only [hcloud i,hδs]
    · rw [show s*1+1+orient δ b*dot (cubeRep r p) (dirs i)-(1+s)=orient δ b*dot (cubeRep r p) (dirs i) by ring]
      rw [mul_max_of_nonneg _ _ (by linarith : 0 ≤ 2*R),mul_zero,max_comm]
  · intro l hl
    dsimp only [sc]; rw [point_affine]
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
    have hs' : s*cubeSign (σ l j) ≤ s := by cases σ l j <;> simp [cubeSign] <;> linarith
    linarith only [hs',hcloud l,hδ',hsep i l (Ne.symm hl)]

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Finset Real

def level (B : ℕ) (R s δ : ℝ) := R^2+1+δ^2+gammaSq B R s

theorem option_minimum {I : Type*} [Fintype I] (β : ℝ) (v : I → ℝ) (i : I)
    (h : ∀ l, l≠i → v l ≤ 0) :
    finiteMin (fun j : Option I => j.elim β (fun l => β-v l)) = β-max 0 (v i) := by
  have h₁ := finiteMin_le (fun j : Option I => j.elim β (fun l => β-v l)) none
  have h₂ := finiteMin_le (fun j : Option I => j.elim β (fun l => β-v l)) (some i)
  apply le_antisymm
  · rcases le_total 0 (v i) with hi | hi
    · rw [max_eq_right hi]; exact h₂
    · rw [max_eq_left hi,sub_zero]; exact h₁
  · apply le_finiteMin; intro j
    cases j with
    | none => exact sub_le_self _ (le_max_left _ _)
    | some l =>
      change β-max 0 (v i) ≤ β-v l
      by_cases hl : l=i
      · subst l; exact sub_le_sub_left (le_max_right _ _) _
      · exact sub_le_sub_left ((h l hl).trans (le_max_left _ _)) _

theorem label_power {X : Type*} [Fintype X] [Nonempty X] {d : ℕ} (C : X → Euclidean d)
    (x : Euclidean d) (z : ℝ) :
    labeledDistance C x^z=(finiteMin fun i => squaredDistance x (C i))^(z/2) := by
  have h₀ : 0 ≤ labeledDistance C x := le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _)
  rw [← CoarseInput.labeled_square,← Real.rpow_natCast_mul h₀]; congr 1; push_cast; ring

theorem point_base {H q B r f N : ℕ} (T R s δ : ℝ) (rows : Fin q → Euclidean f)
    (hrows : ∀ i, normSq (rows i)=1) (w : Euclidean N) (hw : normSq w=1) (hΓ : 0 ≤ gammaSq B R s)
    (a : Labels H q B r) :
    squaredDistance (point T R δ rows a) (base T R s a.1 w ())=level B R s δ := by
  rw [point,base_square T R s a.1 w hw hΓ _ _ _ _ _ (by simp [dot]),sub_self,
    normSq_smul,cubeRep_normSq,hrows]
  have he : normSq (spike a.2.2.1 R) = R^2 := spike_norm_sq _ _
  rw [he]
  cases a.2.2.2.2 <;> simp [orient,level,normSq,dot] <;> ring

theorem point_measurement {H q B r f N : ℕ} (T R s δ z : ℝ) (hR : 0 ≤ R) (hs : 0 ≤ s)
    (hδ : 0 ≤ δ) (hδs : δ ≤ 2*s) (hδ' : δ ≤ 1/2) (rows : Fin q → Euclidean f)
    (hrows : ∀ i, normSq (rows i)=1) (hsep : ∀ i l, i≠l → dot (rows i) (rows l) ≤ 1/2)
    (w : Euclidean N) (hw : normSq w=1) (hΓ : 0 ≤ gammaSq B R s)
    (σ : Fin q → Fin B → Bool) (dirs : Fin q → Euclidean (r+1)) (hv : ∀ i, normSq (dirs i)=1)
    (h : Fin H) (i : Fin q) (j : Fin B) (p : PatternIndex r) (b : Bool) :
    let x := point T R δ rows (h,i,j,p,b)
    let A := level B R s δ
    labeledDistance (base T R s h w) x^z-labeledDistance (measuring T R s h rows w σ dirs) x^z =
      if σ i j then positiveKernel (z/2) R A (orient δ b • cubeRep r p) (dirs i) else 0 := by
  intro x A
  let C := measuring T R s h rows w σ dirs
  let sc := fun l => affine R s (spike j R) (rows i) (orient δ b • cubeRep r p) (rows l) (σ l) (dirs l)
  have hbase : squaredDistance x (base T R s h w ())=A := point_base T R s δ rows hrows w hw hΓ _
  have h₀ : finiteMin (fun j : Unit => squaredDistance x (base T R s h w j))=A := by
    obtain ⟨l,hl⟩ := finiteMin_attained (fun j : Unit => squaredDistance x (base T R s h w j))
    exact hl.symm.trans hbase
  have heq (l : Option (Fin q)) : squaredDistance x (C l) = l.elim A (fun l => A-sc l) := by
    cases l with
    | none => exact hbase
    | some l =>
      have he := measuring_square T R s h rows w σ dirs l (hrows l) (hv l) hw hΓ (T*h) (spike j R)
        (rows i) (orient δ b • cubeRep r p) 0 (by simp [dot])
      change squaredDistance x (C (some l))=squaredDistance x (base T R s h w ())-sc l at he
      rw [hbase] at he; exact he
  obtain ⟨hsc,hwrong⟩ := input_score_max R s δ hR hs hδ hδs hδ' rows hrows hsep σ dirs hv i j p b
  change _-labeledDistance C x^z=_
  rw [label_power,label_power,h₀]
  simp_rw [heq]
  rw [option_minimum A sc i hwrong]
  change max 0 (sc i)=_ at hsc
  rw [hsc]
  cases σ i j <;> simp [positiveKernel,dot_smul_left]

theorem antipodal_response {r : ℕ} (α R A δ : ℝ) (hδ : 0 ≤ δ) (v : Euclidean (r+1)) (p : PatternIndex r) :
    (∑ b : Bool, positiveKernel α R A (orient δ b • cubeRep r p) v) =
      A^α-(A-2*R*δ*absProjection (cubeRep r p) v)^α := by
  rw [Fintype.sum_bool]
  simp only [positiveKernel,orient,if_true,Bool.false_eq_true,if_false,dot_smul_left,neg_mul,absProjection]
  rcases le_total 0 (dot (cubeRep r p) v) with h | h
  · have h₁ := mul_nonneg hδ h
    rw [max_eq_left h₁,max_eq_right (neg_nonpos.mpr h₁),abs_of_nonneg h]
    simp; ring_nf
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos hδ h
    rw [max_eq_right h₁,max_eq_left (neg_nonneg.mpr h₁),abs_of_nonpos h]
    simp; ring_nf

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Finset Real

theorem owned_pair_general {H B q N k : ℕ} [NeZero H] [NeZero B] {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (T R z ε : ℝ) (hz : 1 ≤ z) (h : Fin H) (hR : 4 ≤ R) (hT : 60*R ≤ T)
    (P Q : WeightedPointSet (Ambient B q N)) (hcore : IsUnconstrainedCoreset P Q k z ε)
    (C : I → Ambient B q N) (C' : J → Ambient B q N)
    (hk : H*B+max (Fintype.card I) (Fintype.card J) ≤ k)
    (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R)
    (hC' : ∀ i, euclideanDistance (origin T h) (C' i) ≤ 2*R) :
    let F := replaceCopy T R h C
    let F' := replaceCopy T R h C'
    |(∑ x ∈ ownedSites T R h Q, Q.weight x*(labeledDistance C x^z-labeledDistance C' x^z)) -
      P.sum (fun x => labeledDistance F x^z-labeledDistance F' x^z)| ≤
      ε*(P.sum (fun x => labeledDistance F x^z)+P.sum (fun x => labeledDistance F' x^z))+
      2*(120*z*2^(z-1)*R/T)*Q.sum (fun x => nearestDistance (anchorQuery (H:=H) T R) x^z) := by
  classical
  intro F F'
  let A := anchorQuery (H:=H) (B:=B) (q:=q) (N:=N) T R
  let ρ := nearestDistance A
  let near := Q.support.filter (fun x => ∃ l : Fin H, euclideanDistance x (origin T l) ≤ T/10)
  let g := fun x => if euclideanDistance x (origin T h) ≤ T/10 then
    labeledDistance C x^z-labeledDistance C' x^z else 0
  let K := {l : Fin H // l ≠ h} × Fin B
  haveI : Nonempty (K ⊕ I) := ⟨.inr (Classical.choice inferInstance)⟩
  haveI : Nonempty (K ⊕ J) := ⟨.inr (Classical.choice inferInstance)⟩
  have hK : Fintype.card K ≤ H*B := by
    have hh : Fintype.card {l : Fin H // l ≠ h} ≤ H := by
      simpa using Fintype.card_le_of_injective (fun l : {l : Fin H // l ≠ h} => l.val) Subtype.val_injective
    simpa [K] using Nat.mul_le_mul_right B hh
  have hI : Fintype.card (K ⊕ I) ≤ k := by rw [Fintype.card_sum]; omega
  have hJ : Fintype.card (K ⊕ J) ≤ k := by rw [Fintype.card_sum]; omega
  have hg (x) (hx : x ∈ near) : labeledDistance F x^z-labeledDistance F' x^z = g x := by
    by_cases ha : euclideanDistance x (origin T h) ≤ T/10
    · rw [replace_active_minimum T R h C hC (by linarith) (by linarith) x ha,
        replace_active_minimum T R h C' hC' (by linarith) (by linarith) x ha]
      simp [g,ha]
    · obtain ⟨l,hl⟩ := (mem_filter.mp hx).2
      have hl' : l ≠ h := by rintro rfl; exact ha hl
      rw [replace_inactive_minimum T R h l hl' C hC (by linarith) (by linarith) x hl,
        replace_inactive_minimum T R h l hl' C' hC' (by linarith) (by linarith) x hl]
      simp [g,ha]
  have hfar (x) (hx : x ∈ Q.support \ near) : T/20 ≤ ρ x := by
    apply le_finiteMin
    intro i
    let a := (Fintype.equivFin (Fin H × Fin B)).symm i
    have hnf : ¬ euclideanDistance x (origin T a.1) ≤ T/10 := by
      intro hl
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,a.1,hl⟩)
    have ht := euclideanDistance_triangle x (anchor (q:=q) (N:=N) T R a.1 a.2) (origin T a.1)
    rw [euclideanDistance_comm (anchor T R a.1 a.2) _,anchor_radius T R (by linarith)] at ht
    change T/20 ≤ euclideanDistance x (anchor T R a.1 a.2); linarith
  have hpair := near_pair_comparison P Q hz hcore F F' hI hJ near (filter_subset _ _)
    ρ g (by linarith : 0 ≤ R) (by linarith : 0 < T) hT hfar
    (fun x _ => replace_anchor_distance T R (by linarith) h C hC x)
    (fun x _ => replace_anchor_distance T R (by linarith) h C' hC' x) hg
  have hsum : (∑ x ∈ near, Q.weight x*g x) = ∑ x ∈ nearSites T h Q,
      Q.weight x*(labeledDistance C x^z-labeledDistance C' x^z) := by
    simp only [near,nearSites,sum_filter]
    apply sum_congr rfl; intro x _
    by_cases ha : euclideanDistance x (origin T h) ≤ T/10
    · simp [g,ha,show ∃ l : Fin H, euclideanDistance x (origin T l) ≤ T/10 from ⟨h,ha⟩]
    · simp [g,ha]
  rw [hsum] at hpair
  let W := fun x => Q.weight x*(labeledDistance C x^z-labeledDistance C' x^z)
  let D := P.sum (fun x => labeledDistance F x^z-labeledDistance F' x^z)
  let B₀ := ε*(P.sum (fun x => labeledDistance F x^z)+P.sum (fun x => labeledDistance F' x^z))
  let K₀ := 120*z*2^(z-1)*R/T
  have hz₀ : 0 < z := by linarith
  have hr₀ : 0 < R := by linarith
  have ht₀ : 0 < T := by linarith
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hmass : (∑ x ∈ Q.support \ near, Q.weight x*ρ x^z) ≤ Q.sum (fun x => ρ x^z) :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x _ _ => mul_nonneg (Q.nonneg x)
      (Real.rpow_nonneg (nearestDistance_nonneg A x) _))
  change |(∑ x ∈ nearSites T h Q, W x)-D| ≤ B₀+K₀*_ at hpair
  have hp := hpair.trans (add_le_add (le_refl B₀) (mul_le_mul_of_nonneg_left hmass hK₀))
  have hs : nearSites T h Q ⊆ ownedSites T R h Q := by
    intro x hx
    obtain ⟨hm,hr⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,near_owner T R hr₀.le (by linarith) ht₀ h x hr⟩
  have hf := owned_far_gain T R z hz hr₀.le hT ht₀ h C C' hC hC' Q
  change |(∑ x ∈ ownedSites T R h Q, W x)-D| ≤ B₀+2*K₀*Q.sum (fun x => ρ x^z)
  rw [← sum_sdiff hs,add_sub_assoc]
  apply (abs_add_le _ _).trans
  apply (add_le_add hf hp).trans
  change K₀*_+(B₀+K₀*_) ≤ _
  linarith only

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset
open CoarseInput (origin anchor replaceCopy)

variable {H B q f r N : ℕ}

def law (T R δ : ℝ) (rows : Fin q → Euclidean f) (w : PatternIndex r → ℝ) (hw : ∀ a, 0 ≤ w a) :
    WeightedPointSet (Space B f (r+1) N) :=
  WeightedPointSet.ofWeightedFamily (point (H:=H) (B:=B) (N:=N) T R δ rows)
    (fun a : Labels H q B r => w a.2.2.2.1/2) (fun a => div_nonneg (hw _) (by norm_num))

def copyMass (q B : ℕ) (w : PatternIndex r → ℝ) := (q:ℝ)*B*∑ a, w a

theorem sum_cloud (w : PatternIndex r → ℝ) :
    (∑ a : Fin q × Fin B × PatternIndex r × Bool, w a.2.2.1/2) = copyMass q B w := by
  simp [copyMass,Fintype.sum_prod_type,mul_assoc,show ∀ x : ℝ, 2*(x/2)=x by intro x; ring]

theorem law_mass (T R δ : ℝ) (rows : Fin q → Euclidean f) (w : PatternIndex r → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (law (H:=H) (B:=B) (N:=N) T R δ rows w hw).mass = (H:ℝ)*copyMass q B w := by
  rw [WeightedPointSet.mass,law,WeightedPointSet.weighted_family_sum,Fintype.sum_prod_type]
  simp only [mul_one,sum_cloud,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem near_point (T R δ : ℝ) (rows : Fin q → Euclidean f) (hrows : ∀ i, normSq (rows i)=1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hR : 4 ≤ R) (hT : 20*R ≤ T) (a : Labels H q B r) :
    euclideanDistance (point (N:=N) T R δ rows a) (origin T a.1) ≤ T/10 := by
  let x := point (N:=N) T R δ rows a
  have h := euclideanDistance_triangle x (anchor T R a.1 a.2.2.1) (origin T a.1)
  rw [euclideanDistance_comm (anchor T R a.1 a.2.2.1) (origin T a.1),CoarseInput.anchor_radius T R (by linarith)] at h
  have hh : euclideanDistance x (anchor T R a.1 a.2.2.1) ≤ 2 := by
    rw [euclideanDistance,shell_square _ _ _ _ hrows]
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
    have he : squaredDistance (spike a.2.2.1 R) (spike a.2.2.1 R)=0 := by simp [squaredDistance]
    rw [he,zero_add]
    apply Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩; nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ'),hδ']
  change euclideanDistance x _ ≤ _; linarith

theorem law_pair [NeZero B] {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (T R δ z : ℝ) (rows : Fin q → Euclidean f) (hrows : ∀ i, normSq (rows i)=1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hR : 4 ≤ R) (hT : 20*R ≤ T)
    (w : PatternIndex r → ℝ) (hw : ∀ a, 0 ≤ w a) (h : Fin H)
    (C : I → Space B f (r+1) N) (C' : J → Space B f (r+1) N)
    (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R)
    (hC' : ∀ i, euclideanDistance (origin T h) (C' i) ≤ 2*R) :
    (law (H:=H) T R δ rows w hw).sum (fun x => labeledDistance (replaceCopy T R h C) x^z-
      labeledDistance (replaceCopy T R h C') x^z) =
    ∑ a : Fin q × Fin B × PatternIndex r × Bool, w a.2.2.1/2*
      (labeledDistance C (point T R δ rows (h,a))^z-labeledDistance C' (point T R δ rows (h,a))^z) := by
  classical
  rw [law,WeightedPointSet.weighted_family_sum,Fintype.sum_prod_type,sum_eq_single h]
  · apply sum_congr rfl; intro a _
    have hh := near_point (N:=N) T R δ rows hrows hδ hδ' hR hT (h,a)
    rw [CoarseInput.replace_active_minimum T R h C hC (by linarith) hT _ hh,
      CoarseInput.replace_active_minimum T R h C' hC' (by linarith) hT _ hh]
  · intro l _ hl; apply sum_eq_zero; intro a _
    have hh := near_point (N:=N) T R δ rows hrows hδ hδ' hR hT (l,a)
    rw [CoarseInput.replace_inactive_minimum T R h l hl C hC (by linarith) hT _ hh,
      CoarseInput.replace_inactive_minimum T R h l hl C' hC' (by linarith) hT _ hh,sub_self,mul_zero]
  · simp

theorem law_cell_response (T R s δ z : ℝ) (hR : 0 ≤ R) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hδs : δ ≤ 2*s) (hδ' : δ ≤ 1/2) (rows : Fin q → Euclidean f) (hrows : ∀ i, normSq (rows i)=1)
    (hsep : ∀ i l, i≠l → dot (rows i) (rows l) ≤ 1/2)
    (u : Euclidean N) (hu : normSq u=1) (hΓ : 0 ≤ gammaSq B R s)
    (σ : Fin q → Fin B → Bool) (dirs : Fin q → Euclidean (r+1)) (hv : ∀ i, normSq (dirs i)=1)
    (h : Fin H) (w : PatternIndex r → ℚ) :
    (∑ a : Fin q × Fin B × PatternIndex r × Bool, (w a.2.2.1:ℝ)/2*
      (labeledDistance (base T R s h u) (point T R δ rows (h,a))^z-
       labeledDistance (measuring T R s h rows u σ dirs) (point T R δ rows (h,a))^z)) =
    ∑ i, ∑ j : Fin B, if σ i j then cellTarget r (z/2) R δ (level B R s δ) w (dirs i) else 0 := by
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  simp_rw [point_measurement T R s δ z hR hs hδ hδs hδ' rows hrows hsep u hu hΓ σ dirs hv h i j]
  cases hsign : σ i j with
  | false => simp
  | true =>
    simp only [if_true,← mul_sum,antipodal_response (z/2) R (level B R s δ) δ hδ]
    rfl

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset
open CoarseInput (origin anchor anchorQuery replaceCopy)

variable {H B q f r N : ℕ} [NeZero H] [NeZero B]

theorem shell_le_two {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) : sqrt (1+δ^2) ≤ 2 := by
  apply Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
  nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ'),hδ']

theorem law_anchor_cost (T R δ z : ℝ) (rows : Fin q → Euclidean f) (hrows : ∀ i, normSq (rows i)=1)
    (w : PatternIndex r → ℝ) (hw : ∀ a, 0 ≤ w a) :
    let P := law (H:=H) (B:=B) (N:=N) T R δ rows w hw
    P.sum (fun x => nearestDistance (anchorQuery (H:=H) T R) x^z)=P.mass*(sqrt (1+δ^2))^z := by
  intro P
  rw [← WeightedPointSet.sum_const]
  dsimp only [P,law]
  rw [WeightedPointSet.weighted_family_sum,WeightedPointSet.weighted_family_sum]
  simp only [shell T R δ rows hrows]

theorem law_query_cost {I : Type*} [Fintype I] [Nonempty I] (T R δ z : ℝ) (hz : 0 ≤ z)
    (rows : Fin q → Euclidean f) (hrows : ∀ i, normSq (rows i)=1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hR : 4 ≤ R) (hH : R^z ≤ H) (w : PatternIndex r → ℝ)
    (hw : ∀ a, 0 ≤ w a) (h : Fin H) (C : I → Space B f (r+1) N)
    (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R) :
    let P := law (H:=H) T R δ rows w hw
    P.sum (fun x => labeledDistance (replaceCopy T R h C) x^z) ≤ (2^z+4^z)*P.mass := by
  classical
  intro P
  let F := replaceCopy T R h C
  haveI : Nonempty (({l : Fin H // l ≠ h} × Fin B) ⊕ I) := ⟨.inr (Classical.choice inferInstance)⟩
  have hpoint (l : Fin H) (a : Fin q × Fin B × PatternIndex r × Bool) :
      w a.2.2.1/2*labeledDistance F (point T R δ rows (l,a))^z ≤
      (2^z+(if l=h then (4*R)^z else 0))*(w a.2.2.1/2) := by
    let x := point (N:=N) T R δ rows (l,a)
    have ha : euclideanDistance x (anchor T R l a.2.1) ≤ 2 := by
      rw [euclideanDistance,shell_square T R δ rows hrows]
      simpa [squaredDistance] using shell_le_two hδ hδ'
    have h₀ : 0 ≤ labeledDistance F x := le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _)
    have hwt : 0 ≤ w a.2.2.1/2 := div_nonneg (hw _) (by norm_num)
    rw [mul_comm (w _ / 2)]
    apply mul_le_mul_of_nonneg_right _ hwt
    by_cases he : l=h
    · subst l
      let i : I := Classical.choice inferInstance
      have h₁ := euclideanDistance_triangle x (anchor T R h a.2.1) (origin T h)
      rw [euclideanDistance_comm (anchor T R h a.2.1) (origin T h),CoarseInput.anchor_radius T R (by linarith)] at h₁
      have h₂ := (finiteMin_le (fun j => euclideanDistance x (F j)) (Sum.inr i)).trans
        (euclideanDistance_triangle x (origin T h) (C i))
      change labeledDistance F x ≤ _ at h₂
      have hcost := Real.rpow_le_rpow h₀ (show labeledDistance F x ≤ 4*R by linarith [hC i]) hz
      simp only [if_true]; change labeledDistance F x^z ≤ _
      linarith only [hcost,Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) z]
    · have hcost : labeledDistance F x ≤ 2 :=
        (finiteMin_le (fun j => euclideanDistance x (F j)) (Sum.inl (⟨l,he⟩,a.2.1))).trans ha
      simpa [he] using Real.rpow_le_rpow h₀ hcost hz
  dsimp only [P]
  rw [law_mass,law,WeightedPointSet.weighted_family_sum,Fintype.sum_prod_type]
  apply (sum_le_sum (fun l _ => sum_le_sum (fun a _ => hpoint l a))).trans
  simp only [← mul_sum,sum_cloud,add_mul,ite_mul,zero_mul,mul_zero,sum_add_distrib,sum_ite_irrel,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by linarith : 0 ≤ R)]
  have hmass : 0 ≤ copyMass q B w := by dsimp [copyMass]; exact mul_nonneg (by positivity) (sum_nonneg (fun i _ => hw i))
  linarith only [mul_le_mul_of_nonneg_right hH (show 0 ≤ (4:ℝ)^z*copyMass q B w by positivity)]

theorem local_pair_budget {k : ℕ} {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (R δ z ε : ℝ) (hz : 1 ≤ z) (hε : 0 < ε) (hε₁ : ε ≤ 1) (rows : Fin q → Euclidean f)
    (hrows : ∀ i, normSq (rows i)=1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hR : 4 ≤ R) (hH : R^z ≤ H)
    (w : PatternIndex r → ℝ) (hw : ∀ a, 0 ≤ w a) (Q : WeightedPointSet (Space B f (r+1) N))
    (h : Fin H) (C : I → Space B f (r+1) N) (C' : J → Space B f (r+1) N)
    (hk : H*B+max (Fintype.card I) (Fintype.card J) ≤ k) :
    let T := 100*R/ε
    let P := law (H:=H) T R δ rows w hw
    IsUnconstrainedCoreset P Q k z ε →
    (∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R) →
    (∀ i, euclideanDistance (origin T h) (C' i) ≤ 2*R) →
    |(∑ x ∈ CoarseInput.ownedSites T R h Q, Q.weight x*(labeledDistance C x^z-labeledDistance C' x^z))-
      P.sum (fun x => labeledDistance (replaceCopy T R h C) x^z-labeledDistance (replaceCopy T R h C') x^z)| ≤
      (2*(2^z+4^z)+5*z*2^(z-1)*2^z)*ε*P.mass := by
  intro T P hc hC hC'
  have hRp : 0 < R := by linarith
  have hTp : 0 < T := by dsimp only [T]; positivity
  have hz₀ : 0 ≤ z := by linarith
  have hT : 60*R ≤ T := (le_div_iff₀ hε).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hε₁ hRp.le,hRp.le])
  have hp := CoarseInput.owned_pair_general T R z ε hz h hR hT P Q hc C C' hk hC hC'
  apply hp.trans
  have h₁ := law_query_cost T R δ z hz₀ rows hrows hδ hδ' hR hH w hw h C hC
  have h₂ := law_query_cost T R δ z hz₀ rows hrows hδ hδ' hR hH w hw h C' hC'
  have hcost := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hε.le
  let A := anchorQuery (H:=H) (B:=B) (q:=Inner f (r+1)) (N:=N) T R
  have ha := hc (Fintype.card (Fin H × Fin B)) Fintype.card_pos (by simpa using (show H*B ≤ k by omega)) A
  rw [unconstrainedCost_eq_nearest P z hz₀,unconstrainedCost_eq_nearest Q z hz₀] at ha
  have hs := law_anchor_cost (H:=H) (B:=B) (N:=N) T R δ z rows hrows w hw
  change P.sum (fun x => nearestDistance A x^z)=_ at hs
  rw [hs] at ha
  have hb := Real.rpow_le_rpow (sqrt_nonneg _) (shell_le_two hδ hδ') hz₀
  have hmass : Q.sum (fun x => nearestDistance A x^z) ≤ 2*(2^z)*P.mass := by
    have hh := mul_le_mul_of_nonneg_left hb P.mass_nonneg
    have ha' := (abs_le.mp ha).2
    change _-P.mass*_ ≤ ε*(P.mass*_) at ha'
    have hn : 0 ≤ P.mass*(sqrt (1+δ^2))^z := mul_nonneg P.mass_nonneg (Real.rpow_nonneg (sqrt_nonneg _) _)
    linarith only [ha',hh,mul_le_mul_of_nonneg_right hε₁ hn]
  have he : 120*z*2^(z-1)*R/T=(6/5:ℝ)*z*2^(z-1)*ε := by dsimp only [T]; field_simp; ring
  rw [he]
  change ε*(P.sum _+P.sum _)+2*((6/5:ℝ)*z*2^(z-1)*ε)*Q.sum (fun x => nearestDistance A x^z) ≤ _
  change ε*(P.sum _+P.sum _) ≤ ε*((2^z+4^z)*P.mass+(2^z+4^z)*P.mass) at hcost
  have hh := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2*((6/5:ℝ)*z*2^(z-1)*ε) by positivity)
  nlinarith only [hcost,hh,mul_nonneg (show 0 ≤ z*2^(z-1)*2^z*ε by positivity) P.mass_nonneg]

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset
open CoarseInput (origin replaceCopy)

theorem squared_gain_lower {z : ℝ} (hz : 1 ≤ z) :
    ∃ c : ℝ, 0 < c ∧ ∀ R x y : ℝ, 0 < R → 0 ≤ y → y ≤ x →
    (z=2 ∨ R^2/256 ≤ x ∧ x ≤ 8*R^2) →
      c*R^(z-2)*(x-y) ≤ x^(z/2)-y^(z/2) := by
  by_cases hz₂ : z=2
  · subst z
    refine ⟨1,zero_lt_one,?_⟩
    intro R x y _ _ _ _
    norm_num
  let α := z/2
  have hα : 0 < α := by dsimp [α]; linarith
  obtain ⟨c,hc,hg⟩ := localization_power_gain hα
  refine ⟨c/2,by positivity,?_⟩
  intro R x y hR hy hyx hlevel
  obtain ⟨hx,hx'⟩ := hlevel.resolve_left hz₂
  let r := R^2
  have hr : 0 < r := sq_pos_of_pos hR
  let t := max y (x/2)
  have hlow : 1/1024 ≤ t/r := (le_div_iff₀ hr).mpr (by dsimp only [r,t]; linarith [le_max_right y (x/2),sq_nonneg R])
  have htx : t ≤ x := max_le hyx (by linarith)
  have hh := hg (t/r) (x/r) hlow (div_le_div_of_nonneg_right htx hr.le) ((div_le_iff₀ hr).mpr hx')
  have hscale : r^α/r=R^(z-2) := by
    dsimp only [r,α]; rw [← Real.rpow_natCast_mul hR.le,Real.rpow_sub hR,Real.rpow_two]; congr 2; push_cast; ring
  have hrescale (a : ℝ) (ha : 0 ≤ a) : r^α*(a/r)^α=a^α := by
    rw [Real.div_rpow ha hr.le]; field_simp [(Real.rpow_pos_of_pos hr α).ne']
  have he := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hr.le α)
  rw [mul_sub (r^α) ((x/r)^α) ((t/r)^α),hrescale x (hy.trans hyx),hrescale t (hy.trans (le_max_left _ _)),← sub_div] at he
  have hident : r^α*(c*((x-t)/r))=c*R^(z-2)*(x-t) := by rw [← hscale]; ring
  rw [hident] at he
  have ht : (x-y)/2 ≤ x-t := by dsimp only [t]; rcases le_total y (x/2) with h | h <;> simp [max_eq_left,max_eq_right,h] <;> linarith
  have hp := Real.rpow_le_rpow hy (le_max_left y (x/2)) hα.le
  change y^α ≤ t^α at hp
  change _ ≤ x^α-y^α
  linarith only [he,hp,mul_le_mul_of_nonneg_left ht (show 0 ≤ c*R^(z-2) by positivity)]

theorem flat_budget {z : ℝ} (hz : 1 ≤ z) :
    ∃ K : ℝ, 0 < K ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B]
      {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
      (R δ ε : ℝ) (rows : Fin q → Euclidean f), 0 < ε → ε ≤ 1 → (∀ i, normSq (rows i)=1) →
      0 ≤ δ → δ ≤ 1 → 4 ≤ R → R^z ≤ H →
      ∀ (w : PatternIndex r → ℝ) (hw : ∀ a, 0 ≤ w a) (Q : WeightedPointSet (Space B f (r+1) N))
        (h : Fin H) (C : I → Space B f (r+1) N) (C' : J → Space B f (r+1) N),
      H*B+max (Fintype.card I) (Fintype.card J) ≤ k →
      let T := 100*R/ε
      let P := law (H:=H) T R δ rows w hw
      IsUnconstrainedCoreset P Q k z ε →
      (∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R) →
      (∀ i, euclideanDistance (origin T h) (C' i) ≤ 2*R) →
      (∀ x, labeledDistance C' x ≤ labeledDistance C x) →
      (∀ a : Fin q × Fin B × PatternIndex r × Bool,
        labeledDistance C' (point T R δ rows (h,a))=labeledDistance C (point T R δ rows (h,a))) →
      ∀ (g : Finset (Space B f (r+1) N)) (p : Space B f (r+1) N → ℝ) (t : ℝ), 0 < t →
      g ⊆ CoarseInput.ownedSites T R h Q →
      (∀ x ∈ g, z=2 ∨ R^2/256 ≤ labeledDistance C x^2 ∧ labeledDistance C x^2 ≤ 8*R^2) →
      (∀ x ∈ g, t*p x ≤ labeledDistance C x^2-labeledDistance C' x^2) →
      t*R^(z-2)*(∑ x ∈ g, Q.weight x*p x) ≤ K*ε*P.mass := by
  classical
  obtain ⟨c,hc,hgain⟩ := squared_gain_lower hz
  let K := 2*(2^z+4^z)+5*z*2^(z-1)*2^z
  have hz₀ : 0 < z := by linarith
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K/c,by positivity,?_⟩
  intro H B q f r N k _ _ I J _ _ _ _ R δ ε rows hε hε₁ hr hδ hδ' hR hH w hw Q h C C' hk T P hcore hC hC' hless hflat g p t ht hg hlevel himprove
  have hRp : 0 < R := by linarith
  have hT : 20*R ≤ T := (le_div_iff₀ hε).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hε₁ hRp.le,hRp.le])
  let D := fun x => labeledDistance C x^z-labeledDistance C' x^z
  have hcost := local_pair_budget R δ z ε hz hε hε₁ rows hr hδ hδ' hR hH w hw Q h C C' hk hcore hC hC'
  rw [law_pair T R δ z rows hr hδ hδ' hR hT w hw h C C' hC hC'] at hcost
  simp only [hflat,sub_self,mul_zero,sum_const_zero,sub_zero] at hcost
  have hd {L : Type} [Fintype L] [Nonempty L] (A : L → Space B f (r+1) N) (x) : 0 ≤ labeledDistance A x :=
    le_finiteMin _ _ (fun i => euclideanDistance_nonneg _ _)
  have hD (x) : 0 ≤ D x := sub_nonneg.mpr (Real.rpow_le_rpow (hd C' x) (hless x) hz₀.le)
  have hupper := (sum_le_sum_of_subset_of_nonneg hg (fun x _ _ => mul_nonneg (Q.nonneg x) (hD x))).trans
    (le_trans (le_abs_self _) (show |∑ x ∈ CoarseInput.ownedSites T R h Q, Q.weight x*D x| ≤ K*ε*P.mass from hcost))
  have hlower : (c*t*R^(z-2))*(∑ x ∈ g, Q.weight x*p x) ≤ ∑ x ∈ g, Q.weight x*D x := by
    rw [mul_sum]; apply sum_le_sum; intro x hx
    have hh := hgain R (labeledDistance C x^2) (labeledDistance C' x^2) hRp (sq_nonneg _)
      (pow_le_pow_left₀ (hd C' x) (hless x) 2) (hlevel x hx)
    have he (a : ℝ) (ha : 0 ≤ a) : (a^2)^(z/2)=a^z := by rw [← Real.rpow_natCast_mul ha]; congr 1; push_cast; ring
    rw [he _ (hd C x),he _ (hd C' x)] at hh
    have ht' := mul_le_mul_of_nonneg_left (himprove x hx) (show 0 ≤ c*R^(z-2) by positivity)
    have hh' : c*t*R^(z-2)*p x ≤ D x := by dsimp only [D]; linarith only [ht',hh]
    linarith only [mul_le_mul_of_nonneg_left hh' (Q.nonneg x)]
  have hh := hlower.trans hupper
  apply le_of_mul_le_mul_left (a:=c) _ hc
  rw [show c*(K/c*ε*P.mass)=K*ε*P.mass by field_simp]
  linarith only [hh]

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset

structure FlatFamily {d : ℕ} {I : Type} [Fintype I] [Nonempty I]
    (o u : Euclidean d) (c v : I → Euclidean d) (K t τ : ℝ) (b : I → ℝ) where
  base : I → Euclidean d
  tests : I × Option Bool → Euclidean d
  base_eq : ∀ i, tests (i,none)=base i
  radius_base : ∀ i, euclideanDistance o (base i)=sqrt K
  radius_test : ∀ i, euclideanDistance o (tests i) ≤ sqrt (max K (K+2*t*(|b i.1|+τ)))
  base_cost : ∀ x, dot (x-o) u=0 → ∀ i,
    squaredDistance x (base i)=normSq (x-o)+K-2*dot (x-o) (c i)
  baseline_floor : ∀ x, dot (x-o) u=0 → ∀ i, K-normSq (c i) ≤ squaredDistance x (base i)
  row_gain : ∀ x, dot (x-o) u=0 → ∀ i,
    finiteMin (fun a : Option Bool => squaredDistance x (tests (i,a))) =
      squaredDistance x (base i)-2*t*max (|dot (x-o) (v i)-b i|-τ) 0

theorem make_flat_family {d : ℕ} {I : Type} [Fintype I] [Nonempty I]
    (o u : Euclidean d) (c v : I → Euclidean d) (K t τ : ℝ) (b : I → ℝ)
    (hu : normSq u=1) (ht : 0 ≤ t) (hc : ∀ i, dot (c i) u=0)
    (hv : ∀ i, dot (v i) u=0) (h₀ : ∀ i, normSq (c i) ≤ K)
    (hp : ∀ i, normSq (c i+t • v i) ≤ K+2*t*(b i+τ))
    (hm : ∀ i, normSq (c i+(-t) • v i) ≤ K+2*t*(-b i+τ)) :
    Nonempty (FlatFamily o u c v K t τ b) := by
  classical
  choose C hC hc₀ using fun i => reserve_height_prescription u (c i) K hu (hc i) (h₀ i)
  choose P hP hp₀ using fun i => reserve_height_prescription u (c i+t • v i) (K+2*t*(b i+τ))
    hu (by rw [dot_add_left,dot_smul_left,hc,hv]; ring) (hp i)
  choose M hM hm₀ using fun i => reserve_height_prescription u (c i+(-t) • v i) (K+2*t*(-b i+τ))
    hu (by rw [dot_add_left,dot_smul_left,hc,hv]; ring) (hm i)
  let centers := fun p : I × Option Bool => o+p.2.elim (C p.1) (fun b => if b then P p.1 else M p.1)
  have hr (e : Euclidean d) : euclideanDistance o (o+e) = sqrt (normSq e) := by
    rw [euclideanDistance,CoarseInput.squared_translate,sub_self,squaredDistance_eq_normSq_sub,zero_sub,normSq_neg]
  refine ⟨⟨fun i => o+C i,centers,fun _ => rfl,fun i => by rw [hr,hC],?_,?_,?_,?_⟩⟩
  · rintro ⟨i,a⟩
    dsimp only [centers]
    rw [hr]; apply Real.sqrt_le_sqrt
    cases a with
    | none => exact (hC i).le.trans (le_max_left _ _)
    | some a =>
      apply le_trans _ (le_max_right _ _)
      cases a
      · change normSq (M i) ≤ _; rw [hM]; linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (b i)) ht]
      · change normSq (P i) ≤ _; rw [hP]; linarith only [mul_le_mul_of_nonneg_left (le_abs_self (b i)) ht]
  · intro x hx i; rw [CoarseInput.squared_translate,hc₀ i _ hx,squaredDistance_eq]; ring
  · intro x hx i; rw [CoarseInput.squared_translate,hc₀ i _ hx]; linarith only [squaredDistance_nonneg (x-o) (c i)]
  · intro x hx i
    let y := x-o
    let D := squaredDistance x (o+C i)
    let a := dot y (v i)-b i
    have hcost (l : Option Bool) : squaredDistance x (centers (i,l)) =
        D + l.elim 0 (fun p => if p then 2*t*(τ-a) else 2*t*(τ+a)) := by
      cases l with
      | none => simp [centers,D]
      | some p =>
        dsimp only [D,centers,a,y]
        cases p <;> simp only [Option.elim_some,Bool.false_eq_true,if_false,if_true] <;> simp only [CoarseInput.squared_translate] <;>
          simp only [hm₀ i _ hx,hp₀ i _ hx,hc₀ i _ hx] <;> simp only [squaredDistance_eq,dot_add_right,dot_smul_right] <;> ring
    simp_rw [hcost]
    change (finiteMin fun _ : Option Bool => _) = D-2*t*max (|a|-τ) 0
    have hl (p : Option Bool) : D-2*t*max (|a|-τ) 0 ≤ D+p.elim 0 (fun p => if p then 2*t*(τ-a) else 2*t*(τ+a)) := by
      have hzero := mul_nonneg ht (le_max_right (|a|-τ) 0)
      have h₁ := mul_le_mul_of_nonneg_left (le_max_left (|a|-τ) 0) ht
      cases p with
      | none => dsimp; linarith only [hzero]
      | some p =>
        cases p <;> dsimp <;> linarith only [h₁,mul_le_mul_of_nonneg_left (neg_le_abs a) ht,mul_le_mul_of_nonneg_left (le_abs_self a) ht]
    apply le_antisymm _ (le_finiteMin _ _ hl)
    by_cases hflat : |a| ≤ τ
    · rw [max_eq_right (by linarith : |a|-τ ≤ 0),mul_zero,sub_zero]
      exact (finiteMin_le _ none).trans_eq (by simp)
    rw [max_eq_left (by linarith : 0 ≤ |a|-τ)]
    by_cases ha : 0 ≤ a
    · rw [abs_of_nonneg ha]; exact (finiteMin_le _ (some true)).trans_eq (by dsimp; ring)
    · rw [abs_of_neg (lt_of_not_ge ha)]; exact (finiteMin_le _ (some false)).trans_eq (by dsimp; ring)

namespace FlatFamily
variable {d : ℕ} {I : Type} [Fintype I] [Nonempty I] {o u : Euclidean d} {c v : I → Euclidean d}
    {K t τ : ℝ} {b : I → ℝ} (F : FlatFamily o u c v K t τ b)

theorem enlarged_le (x : Euclidean d) : labeledDistance F.tests x ≤ labeledDistance F.base x := by
  obtain ⟨i,hi⟩ := finiteMin_attained (fun i => euclideanDistance x (F.base i))
  apply (finiteMin_le _ (i,none)).trans
  change euclideanDistance x (F.tests (i,none)) ≤ labeledDistance F.base x
  rw [F.base_eq]; exact hi.le

theorem min_square_le_row (x : Euclidean d) (i : I) : labeledDistance F.tests x^2 ≤
    finiteMin (fun a : Option Bool => squaredDistance x (F.tests (i,a))) := by
  rw [CoarseInput.labeled_square]
  apply le_finiteMin; intro a
  exact finiteMin_le _ (i,a)

theorem own_gain (x : Euclidean d) (hx : dot (x-o) u=0) (i : I)
    (hi : labeledDistance F.base x^2=squaredDistance x (F.base i)) :
    2*t*max (|dot (x-o) (v i)-b i|-τ) 0 ≤ labeledDistance F.base x^2-labeledDistance F.tests x^2 := by
  have hh := F.min_square_le_row x i
  rw [F.row_gain _ hx,← hi] at hh
  linarith

theorem input_flat (x : Euclidean d) (hx : dot (x-o) u=0)
    (hflat : ∀ i, labeledDistance F.base x^2 ≤ squaredDistance x (F.base i)-2*t*max (|dot (x-o) (v i)-b i|-τ) 0) :
    labeledDistance F.tests x=labeledDistance F.base x := by
  apply le_antisymm (F.enlarged_le x)
  apply (sq_le_sq₀ (le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _))
    (le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _))).mp
  change labeledDistance F.base x^2 ≤ labeledDistance F.tests x^2
  rw [CoarseInput.labeled_square F.tests x]
  apply le_finiteMin; rintro ⟨i,a⟩
  exact ((hflat i).trans_eq (F.row_gain x hx i).symm).trans (finiteMin_le _ a)

end FlatFamily
end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Finset Real
open CoarseInput (origin anchor)

structure Parts (B f d N : ℕ) where
  axis : ℝ
  col : Euclidean B
  row : Euclidean f
  cloud : Euclidean d
  reserve : Euclidean N

def parts {B f d N : ℕ} (x : Space B f d N) : Parts B f d N :=
  let a := fromCoordinates (V:=CoarseInput.Axis B (Inner f d) N) x
  let m := fromCoordinates (V:=Fin f ⊕ Fin d) (fun i => a (.inr (.inr (.inl i))))
  ⟨a (.inl ()),fun j => a (.inr (.inl j)),fun i => m (.inl i),fun t => m (.inr t),
    fun l => a (.inr (.inr (.inr l)))⟩

theorem assemble {B f d N : ℕ} (x : Space B f d N) :
    blocks (parts x).axis (parts x).col (parts x).row (parts x).cloud (parts x).reserve=x := by
  apply Eq.trans _ (toCoordinates_fromCoordinates (V:=CoarseInput.Axis B (Inner f d) N) x)
  apply congrArg toCoordinates
  funext j
  rcases j with a | j
  · cases a; rfl
  rcases j with j | j
  · rfl
  rcases j with j | j
  · let m : Euclidean (Inner f d) := fun i => fromCoordinates (V:=CoarseInput.Axis B (Inner f d) N) x (.inr (.inr (.inl i)))
    have he : Sum.elim (parts x).row (parts x).cloud = fromCoordinates (V:=Fin f ⊕ Fin d) m := by
      funext i; cases i <;> rfl
    change toCoordinates (Sum.elim (parts x).row (parts x).cloud) j=m j
    rw [he,toCoordinates_fromCoordinates]
  · rfl

theorem reserve_dot {B f d N : ℕ} (x : Space B f d N) (w : Euclidean N) :
    dot x (CoarseInput.reserveVector w)=dot (parts x).reserve w := by
  conv_lhs => rw [← assemble x]
  rw [blocks,CoarseInput.reserveVector,dot_toCoordinates]; simp [CoarseInput.coords,dot,Fintype.sum_sum_type]

theorem distance_anchor {B f d N H : ℕ} (T R : ℝ) (h : Fin H) (j : Fin B) (x : Space B f d N) :
    (euclideanDistance x (anchor T R h j))^2 =
      ((parts x).axis-T*h)^2+normSq ((parts x).col-spike j R)+normSq (parts x).row+
        normSq (parts x).cloud+normSq (parts x).reserve := by
  rw [euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _)]
  conv_lhs => rw [← assemble x,anchor_blocks (f:=f) (d:=d),blocks_square]
  simp only [squaredDistance_eq_normSq_sub,sub_zero]

theorem good_parts {B f d N H : ℕ} (T R : ℝ) (h : Fin H) (j : Fin B) (x : Space B f d N)
    (hr : euclideanDistance x (anchor T R h j) ≤ 3) :
    normSq ((parts x).col-spike j R) ≤ 9 ∧ normSq (parts x).row ≤ 9 ∧
    normSq (parts x).cloud ≤ 9 ∧ normSq (parts x).reserve ≤ 9 := by
  have he := pow_le_pow_left₀ (euclideanDistance_nonneg _ _) hr 2
  rw [distance_anchor] at he
  have h₁ := normSq_nonneg ((parts x).col-spike j R)
  have h₂ := normSq_nonneg (parts x).row
  have h₃ := normSq_nonneg (parts x).cloud
  have h₄ := normSq_nonneg (parts x).reserve
  have h₅ := sq_nonneg ((parts x).axis-T*h)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def colSize {B : ℕ} (e : Euclidean B) := ∑ j, |e j|

theorem signed_col_size {B : ℕ} (e : Euclidean B) (σ : Fin B → Bool) :
    |dot e (signVec σ)| ≤ colSize e := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro j _
  rw [abs_mul]
  cases h : σ j <;> simp [signVec,h,cubeSign]

theorem col_size_add {B : ℕ} (e e' : Euclidean B) : colSize (e+e') ≤ colSize e+colSize e' := by
  rw [colSize,colSize,colSize,← sum_add_distrib]
  exact sum_le_sum (fun i _ => abs_add_le _ _)

theorem col_size_norm {B : ℕ} (e : Euclidean B) : colSize e ≤ sqrt B*sqrt (normSq e) := by
  have hh := Real.sum_sqrt_mul_sqrt_le (univ : Finset (Fin B)) (fun _ => zero_le_one (α:=ℝ))
    (fun i => sq_nonneg (e i))
  have he : ∑ i, e i^2=normSq e := by simp [normSq,dot,← sq]
  simpa only [sqrt_one,one_mul,Real.sqrt_sq_eq_abs,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,he,colSize] using hh

theorem good_column_size {B f d N H : ℕ} (T R : ℝ) (hR : 0 ≤ R) (hB : (B:ℝ) ≤ R^2)
    (h : Fin H) (j : Fin B) (x : Space B f d N) (hr : euclideanDistance x (anchor T R h j) ≤ 3) :
    colSize (parts x).col ≤ 4*R := by
  let e := (parts x).col-spike j R
  have h₀ := (good_parts T R h j x hr).1
  have h₁ := col_size_norm e
  have h₂ : sqrt (normSq e) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact h₀⟩
  have h₃ := Real.sqrt_le_iff.mpr ⟨hR,hB⟩
  have h₄ := mul_le_mul h₃ h₂ (sqrt_nonneg _) hR
  have h₅ := col_size_add e (spike j R)
  rw [show e+spike j R=(parts x).col by dsimp [e]; abel] at h₅
  have hs : colSize (spike j R)=R := by simp [colSize,spike,apply_ite abs,abs_of_nonneg hR]
  rw [hs] at h₅
  linarith only [h₁,h₄,h₅]

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset
open CoarseInput (origin anchor)

def signal {B f d N : ℕ} (E : Euclidean B) (F : Euclidean f) (U : Euclidean d) :
    Space B f d N := blocks 0 E F U 0

theorem signal_dot {B f d N : ℕ} (x : Space B f d N) (e : Euclidean B) (v : Euclidean f) (u : Euclidean d) :
    dot x (signal e v u)=dot (parts x).col e+dot (parts x).row v+dot (parts x).cloud u := by
  conv_lhs => rw [← assemble x]
  rw [signal,blocks,blocks,dot_toCoordinates]
  have ht (t : ℝ) (E : Euclidean B) (F : Euclidean (Inner f d)) (W : Euclidean N)
      (E' : Euclidean B) (F' : Euclidean (Inner f d)) :
      dot (CoarseInput.coords t E F W) (CoarseInput.coords 0 E' F' (0:Euclidean N)) = dot E E'+dot F F' := by
    simp [dot,CoarseInput.coords,Fintype.sum_sum_type]
  rw [ht,dot_toCoordinates]; simp [dot,Fintype.sum_sum_type,add_assoc]

theorem signal_pair {B f d N : ℕ} (e e' : Euclidean B) (v v' : Euclidean f) (u u' : Euclidean d) :
    dot (signal (N:=N) e v u) (signal e' v' u')=dot e e'+dot v v'+dot u u' := by
  rw [signal,signal,blocks,blocks,dot_toCoordinates]
  have hh (E E' : Euclidean B) (F F' : Euclidean (Inner f d)) :
      dot (CoarseInput.coords 0 E F (0:Euclidean N)) (CoarseInput.coords 0 E' F' (0:Euclidean N)) = dot E E'+dot F F' := by
    simp [dot,CoarseInput.coords,Fintype.sum_sum_type]
  rw [hh,dot_toCoordinates]; simp [dot,Fintype.sum_sum_type,add_assoc]

theorem signal_norm {B f d N : ℕ} (e : Euclidean B) (v : Euclidean f) (u : Euclidean d) :
    normSq (signal (N:=N) e v u)=normSq e+normSq v+normSq u := signal_pair _ _ _ _ _ _

theorem signal_reserve {B f d N : ℕ} (e : Euclidean B) (v : Euclidean f) (u : Euclidean d) (w : Euclidean N) :
    dot (signal e v u) (CoarseInput.reserveVector w)=0 := by
  rw [signal,blocks,CoarseInput.reserveVector,dot_toCoordinates]
  simp [dot,CoarseInput.coords,Fintype.sum_sum_type]

theorem signal_relative {B f d N H : ℕ} (T : ℝ) (h : Fin H) (x : Space B f d N)
    (e : Euclidean B) (v : Euclidean f) (u : Euclidean d) :
    dot (x-origin T h) (signal e v u)=dot (parts x).col e+dot (parts x).row v+dot (parts x).cloud u := by
  rw [dot_comm,dot_sub_right,dot_comm _ x,signal_dot,dot_comm _ (origin T h)]
  have hh : dot (origin T h) (signal (N:=N) e v u)=0 := by
    rw [origin,signal,blocks,dot_toCoordinates]; simp [dot,CoarseInput.coords,Fintype.sum_sum_type]
  rw [hh,sub_zero]

theorem point_signal {H B q f r N : ℕ} (T R δ : ℝ) (h : Fin H) (rows : Fin q → Euclidean f)
    (a : Labels H q B r) (e : Euclidean B) (v : Euclidean f) (u : Euclidean (r+1)) :
    dot (point (N:=N) T R δ rows a-origin T h) (signal e v u)=
      dot (spike a.2.2.1 R) e+dot (rows a.2.1) v+dot (orient δ a.2.2.2.2 • cubeRep r a.2.2.2.1) u := by
  rw [signal_relative]
  have hh (V : Type) [Fintype V] (g : V → ℝ) (i : V) :
      fromCoordinates (V:=V) (toCoordinates g) i=g i := by simp [fromCoordinates,toCoordinates]
  simp only [parts,point,blocks,hh,CoarseInput.coords,Sum.elim_inr,Sum.elim_inl]

def rowLabel {q f : ℕ} [NeZero q] (rows : Fin q → Euclidean f) (F : Euclidean f) : Fin q :=
  Classical.choose (finiteMin_attained (fun i => -dot F (rows i)))

theorem rowLabel_max {q f : ℕ} [NeZero q] (rows : Fin q → Euclidean f) (F : Euclidean f) (l : Fin q) :
    dot F (rows l) ≤ dot F (rows (rowLabel rows F)) := by
  have hh := Classical.choose_spec (finiteMin_attained (fun i => -dot F (rows i)))
  change -dot F (rows (rowLabel rows F))=_ at hh
  linarith only [hh,finiteMin_le (fun i => -dot F (rows i)) l]

theorem column_owner {H B f d N : ℕ} [NeZero H] [NeZero B] (T R : ℝ) (hR : 0 < R) (x : Space B f d N) :
    let a := CoarseInput.owner (H:=H) T R x
    ∀ j, (parts x).col j ≤ (parts x).col a.2 := by
  intro a j
  let e := Fintype.equivFin (Fin H × Fin B)
  have hh := (CoarseInput.owner_distance (H:=H) T R x).le.trans (nearestDistance_le _ x (e (a.1,j)))
  have he : CoarseInput.anchorQuery (q:=Inner f d) (N:=N) T R (e (a.1,j))=anchor T R a.1 j := by simp [CoarseInput.anchorQuery,e]
  rw [he] at hh
  have hs := pow_le_pow_left₀ (euclideanDistance_nonneg _ _) hh 2
  rw [distance_anchor,distance_anchor] at hs
  simp only [← squaredDistance_eq_normSq_sub,squaredDistance_eq,spike_norm_sq,dot_spike_right] at hs
  change (parts x).col j ≤ (parts x).col (CoarseInput.owner (H:=H) T R x).2
  apply le_of_mul_le_mul_right (a:=R) _ hR
  have hns (l : Fin B) : normSq (spike l R)=R^2 := spike_norm_sq _ _
  simp only [hns,a] at hs
  linarith only [hs]

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset
open CoarseInput (origin owner anchor anchorQuery ownedSites)

structure Context (H B q f r N k : ℕ) (z : ℝ) where
  R : ℝ
  δ : ℝ
  ε : ℝ
  hR : 512 ≤ R
  hδ : 0 ≤ δ
  hδ' : δ ≤ 1/64
  hε : 0 < ε
  hε' : ε ≤ 1
  hH : R^z ≤ H
  hk : 3*(H*B)+3*q+2 ≤ k
  rows : Fin q → Euclidean f
  hrow : ∀ i, normSq (rows i)=1
  hsep : ∀ i l, i≠l → dot (rows i) (rows l) ≤ 1/2
  w : PatternIndex r → ℝ
  hw : ∀ a, 0 ≤ w a
  Q : WeightedPointSet (Space B f (r+1) N)
  res : Euclidean N
  hres : normSq res=1
  horth : ∀ x ∈ Q.support, dot x (CoarseInput.reserveVector res)=0
  hcore : IsUnconstrainedCoreset (law (H:=H) (B:=B) (N:=N) (100*R/ε) R δ rows w hw) Q k z ε

namespace Context
variable {H B q f r N k : ℕ} {z : ℝ} [NeZero H] [NeZero B] [NeZero q]

variable (s : Context H B q f r N k z)

def T := 100*s.R/s.ε
def P := law (H:=H) (B:=B) (N:=N) s.T s.R s.δ s.rows s.w s.hw
def near (h : Fin H) := ownedSites s.T s.R h s.Q
def rho (x : Space B f (r+1) N) := nearestDistance (anchorQuery (H:=H) s.T s.R) x
def good (h : Fin H) := (s.near h).filter (fun x => z=2 ∨ s.rho x ≤ 3)
def row (x : Space B f (r+1) N) := rowLabel s.rows (parts x).row
def col (x : Space B f (r+1) N) := (owner (H:=H) s.T s.R x).2
def deltaCol (x : Space B f (r+1) N) := (parts x).col-spike (s.col x) s.R

theorem good_support (h : Fin H) (x) (hx : x ∈ s.good h) : x ∈ s.Q.support :=
  (mem_filter.mp (mem_filter.mp hx).1).1

theorem good_anchor (h : Fin H) (x) (hx : x ∈ s.good h) :
    euclideanDistance x (anchor s.T s.R h (s.col x))=s.rho x := by
  have hown := CoarseInput.owner_distance (H:=H) s.T s.R x
  have he : (owner s.T s.R x).1=h := (mem_filter.mp (mem_filter.mp hx).1).2
  rwa [he] at hown

theorem orth (h : Fin H) (x) (hx : x ∈ s.Q.support) :
    dot (x-origin s.T h) (CoarseInput.reserveVector s.res)=0 := by
  rw [dot_comm,dot_sub_right,dot_comm _ x,s.horth x hx,dot_comm _ (origin s.T h),CoarseInput.reserve_origin,sub_zero]

theorem input_orth (h : Fin H) (a : Labels H q B r) :
    dot (point (N:=N) s.T s.R s.δ s.rows a-origin s.T h) (CoarseInput.reserveVector s.res)=0 := by
  rw [dot_comm,dot_sub_right,dot_comm _ (point _ _ _ _ _),dot_comm _ (origin s.T h),CoarseInput.reserve_origin,sub_zero]
  rw [point,blocks,CoarseInput.reserveVector,dot_toCoordinates]
  simp [CoarseInput.coords,dot,Fintype.sum_sum_type]

theorem family_winner {I : Type} [Fintype I] [Nonempty I] (h : Fin H)
    {c v : I → Space B f (r+1) N} {K t τ : ℝ} {b : I → ℝ}
    (F : FlatFamily (origin s.T h) (CoarseInput.reserveVector s.res) c v K t τ b)
    (x : Space B f (r+1) N) (hx : dot (x-origin s.T h) (CoarseInput.reserveVector s.res)=0)
    (i : I) (hi : ∀ l, dot (x-origin s.T h) (c l) ≤ dot (x-origin s.T h) (c i)) :
    labeledDistance F.base x^2=squaredDistance x (F.base i) := by
  rw [CoarseInput.labeled_square]
  apply le_antisymm (finiteMin_le _ i)
  apply le_finiteMin; intro l
  rw [F.base_cost x hx i,F.base_cost x hx l]; linarith only [hi l]

theorem family_budget (z : ℝ) (hz : 1 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z) (h : Fin H) {I : Type} [Fintype I] [Nonempty I]
      (c v : I → Space B f (r+1) N) (K t τ : ℝ) (b : I → ℝ)
      (F : FlatFamily (origin s.T h) (CoarseInput.reserveVector s.res) c v K t τ b),
      0 < t → H*B+3*Fintype.card I ≤ k →
      K ≤ (3*s.R/2)^2 → (∀ i, K+2*t*(|b i|+τ) ≤ (3*s.R/2)^2) →
      (∀ i, s.R^2/256 ≤ K-normSq (c i)) →
      ∀ winner : Space B f (r+1) N → I,
      (∀ x ∈ s.good h, ∀ l, dot (x-origin s.T h) (c l) ≤ dot (x-origin s.T h) (c (winner x))) →
      (∀ a : Fin q × Fin B × PatternIndex r × Bool, ∃ j : I, ∀ l,
        let x := point (N:=N) s.T s.R s.δ s.rows (h,a)
        2*t*max (|dot (x-origin s.T h) (v l)-b l|-τ) 0 ≤
          2*(dot (x-origin s.T h) (c j)-dot (x-origin s.T h) (c l))) →
      (2*t)*s.R^(z-2)*(∑ x ∈ s.good h, s.Q.weight x*max (|dot (x-origin s.T h) (v (winner x))-b (winner x)|-τ) 0) ≤
        C*s.ε*s.P.mass := by
  classical
  obtain ⟨C,hC,hflat⟩ := flat_budget hz
  refine ⟨C,hC,?_⟩
  intro H B q f r N k _ _ _ s h I _ _ c v K t τ b F ht hk hK hK' hfloor winner hwin hinput
  have hR := s.hR
  have hRp : 0 < s.R := by linarith
  have hC' (i : I) : euclideanDistance (origin s.T h) (F.base i) ≤ 3*s.R/2 := by
    rw [F.radius_base]; exact Real.sqrt_le_iff.mpr ⟨by positivity,hK⟩
  apply hflat s.R s.δ s.ε s.rows s.hε s.hε' s.hrow s.hδ (by linarith [s.hδ']) (by linarith) s.hH s.w s.hw s.Q h F.base F.tests
    (by simp [Fintype.card_prod,Fintype.card_option]; omega) s.hcore (fun i => (hC' i).trans (by linarith))
    (fun i => (F.radius_test i).trans ((Real.sqrt_le_iff.mpr ⟨by positivity,max_le hK (hK' _)⟩).trans (by linarith)))
    F.enlarged_le _ (s.good h) _ (2*t) (by positivity) (filter_subset _ _) _ _
  · intro a
    let x := point (N:=N) s.T s.R s.δ s.rows (h,a)
    have hx := s.input_orth h (h,a)
    obtain ⟨j,hj⟩ := hinput a
    apply F.input_flat x hx; intro l
    rw [CoarseInput.labeled_square]
    apply (finiteMin_le _ j).trans
    rw [F.base_cost x hx j,F.base_cost x hx l]; linarith only [hj l]
  · intro x hx
    have horth := s.orth h x (s.good_support h x hx)
    have hi := s.family_winner h F x horth (winner x) (hwin x hx)
    rw [hi]
    rcases (mem_filter.mp hx).2 with he | he
    · exact Or.inl he
    right
    refine ⟨(hfloor _).trans (F.baseline_floor x horth _),?_⟩
    have ha := s.good_anchor h x hx
    have hd := euclideanDistance_triangle x (anchor s.T s.R h (s.col x)) (origin s.T h)
    rw [ha,euclideanDistance_comm (anchor s.T s.R h (s.col x)) _,CoarseInput.anchor_radius _ _ hRp.le] at hd
    have hh := euclideanDistance_triangle x (origin s.T h) (F.base (winner x))
    have hh' : euclideanDistance x (F.base (winner x)) ≤ 11*s.R/4 := by linarith [hC' (winner x)]
    have hs := pow_le_pow_left₀ (euclideanDistance_nonneg _ _) hh' 2
    rw [euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _)] at hs
    nlinarith only [hs,sq_nonneg s.R]
  · intro x hx
    have hx' := s.orth h x (s.good_support h x hx)
    exact F.own_gain x hx' _ (s.family_winner h F x hx' (winner x) (hwin x hx))

end Context
end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset
open CoarseInput (origin)

theorem perturb_norm {d : ℕ} (a v : Euclidean d) {R M t : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (ha : normSq a=R^2) (hv : normSq v ≤ M^2) :
    normSq (a+t • v) ≤ (R+|t| *M)^2 := by
  have hs := measurement_dot_bound a v hR hM ha.le hv
  rw [normSq_add,normSq_smul,dot_smul_right,ha]
  have h₁ := mul_le_mul_of_nonneg_left hv (sq_nonneg t)
  have h₂ : t*dot a v ≤ |t| *(R*M) :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hs (abs_nonneg _)))
  nlinarith only [h₁,h₂,show (|t| *M)^2=t^2*M^2 by rw [mul_pow,sq_abs]]

namespace Context
variable {H B q f r N k : ℕ} {z : ℝ} [NeZero H] [NeZero B] [NeZero q]

def rowBase (s : Context H B q f r N k z) (i : Fin q) : Space B f (r+1) N :=
  s.R • signal 0 (s.rows i) 0

theorem rowBase_norm (s : Context H B q f r N k z) (i : Fin q) : normSq (s.rowBase i)=s.R^2 := by
  rw [rowBase,normSq_smul,signal_norm,s.hrow]; simp [normSq,dot]

theorem rowBase_proj (s : Context H B q f r N k z) (h : Fin H) (x : Space B f (r+1) N) (i : Fin q) :
    dot (x-origin s.T h) (s.rowBase i)=s.R*dot (parts x).row (s.rows i) := by
  rw [rowBase,dot_smul_right,signal_relative]; simp [dot]

theorem rowBase_input (s : Context H B q f r N k z) (h : Fin H) (a : Labels H q B r) (i : Fin q) :
    dot (point (N:=N) s.T s.R s.δ s.rows a-origin s.T h) (s.rowBase i)=s.R*dot (s.rows a.2.1) (s.rows i) := by
  rw [rowBase,dot_smul_right,point_signal]; simp [dot]

theorem row_tests (z : ℝ) (hz : 1 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z) (h : Fin H) (v : Fin q → Space B f (r+1) N) (b : Fin q → ℝ)
      (t τ M : ℝ), 0 < t → 0 ≤ τ → 0 ≤ M → t*M ≤ s.R/16 → t*τ ≤ s.R^2/16 →
      (∀ i, t*|b i| ≤ s.R^2/16) → (∀ i, normSq (v i) ≤ M^2) →
      (∀ i, dot (v i) (CoarseInput.reserveVector s.res)=0) →
      (∀ a : Fin q × Fin B × PatternIndex r × Bool, ∀ l : Fin q,
        let x := point (N:=N) s.T s.R s.δ s.rows (h,a)
        let e := max (|dot (x-origin s.T h) (v l)-b l|-τ) 0
        (l=a.1 → e=0) ∧ 2*t*e ≤ s.R) →
      (2*t)*s.R^(z-2)*(∑ x ∈ s.good h, s.Q.weight x*max (|dot (x-origin s.T h) (v (s.row x))-b (s.row x)|-τ) 0) ≤ C*s.ε*s.P.mass := by
  obtain ⟨C,hC,hbudget⟩ := family_budget z hz
  refine ⟨C,hC,?_⟩
  intro H B q f r N k _ _ _ s h v b t τ M ht hτ hM hsmall hτ' hb hv horth hinput
  have hR := s.hR
  have hr : 0 < s.R := by linarith
  have hbound (i : Fin q) (w : ℝ) (hw : |w|=t) :
      normSq (s.rowBase i+w • v i) ≤ (17*s.R/16)^2 := by
    apply (perturb_norm _ _ hr.le hM (s.rowBase_norm i) (hv i)).trans
    rw [hw]; apply pow_le_pow_left₀ (by positivity); linarith only [hsmall]
  have hp (i : Fin q) : normSq (s.rowBase i+t • v i) ≤ 2*s.R^2+2*t*(b i+τ) := by
    have hh := hbound i t (abs_of_pos ht)
    nlinarith only [hh,hb i,mul_le_mul_of_nonneg_left (neg_le_abs (b i)) ht.le,mul_nonneg ht.le hτ,sq_nonneg s.R]
  have hm (i : Fin q) : normSq (s.rowBase i+(-t) • v i) ≤ 2*s.R^2+2*t*(-b i+τ) := by
    have hh := hbound i (-t) (by rw [abs_neg,abs_of_pos ht])
    nlinarith only [hh,hb i,mul_le_mul_of_nonneg_left (le_abs_self (b i)) ht.le,mul_nonneg ht.le hτ,sq_nonneg s.R]
  obtain ⟨F⟩ := make_flat_family (origin s.T h) (CoarseInput.reserveVector s.res) s.rowBase v (2*s.R^2) t τ b
    (CoarseInput.reserve_unit _ s.hres) ht.le (fun i => by rw [rowBase,dot_smul_left,signal_reserve,mul_zero]) horth
    (fun i => by rw [rowBase_norm]; linarith [sq_nonneg s.R]) hp hm
  apply hbudget s h s.rowBase v (2*s.R^2) t τ b F ht
    (by have hh := s.hk; simp only [Fintype.card_fin]; omega)
    (by nlinarith only [sq_nonneg s.R]) (fun i => by nlinarith only [hb i,hτ',sq_nonneg s.R])
    (fun i => by rw [rowBase_norm]; nlinarith only [sq_nonneg s.R]) s.row
    (fun x _ l => by simp only [rowBase_proj]; exact mul_le_mul_of_nonneg_left (rowLabel_max _ _ _) hr.le)
  intro a
  refine ⟨a.1,fun l => ?_⟩
  have h₁ := hinput a l
  simp only [rowBase_input]
  by_cases he : l=a.1
  · rw [h₁.1 he,he]; ring_nf; exact le_rfl
  · have hh := s.hsep a.1 l (Ne.symm he)
    rw [show dot (s.rows a.1) (s.rows a.1)=1 from s.hrow a.1]
    linarith only [h₁.2,mul_le_mul_of_nonneg_left hh hr.le]

end Context
end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud.Context
open Real Finset
open CoarseInput (origin)

private theorem column_max_abs0 (a : ℝ) : max |a| 0=|a| := max_eq_left (abs_nonneg _)

private theorem col_pair {B f d N : ℕ} (e e' : Euclidean B) :
    dot (signal (f:=f) (d:=d) (N:=N) e 0 0) (signal e' 0 0)=dot e e' := by
  rw [signal_pair]; simp [dot]

private theorem col_unit {B f d N : ℕ} (j : Fin B) (t : ℝ) :
    normSq (signal (f:=f) (d:=d) (N:=N) (spike j t) 0 0)=t^2 := by
  rw [normSq,col_pair,spike_norm_sq]

private theorem col_at {H B f d N : ℕ} (T : ℝ) (h : Fin H) (x : Space B f d N) (e : Euclidean B) :
    dot (x-origin T h) (signal e 0 0)=dot (parts x).col e := by rw [signal_relative]; simp [dot]

private theorem input_col {H B f q r N : ℕ} (T R δ : ℝ) (h : Fin H) (rows : Fin q → Euclidean f)
    (a : Labels H q B r) (e : Euclidean B) :
    dot (point (N:=N) T R δ rows a-origin T h) (signal e 0 0)=dot (spike a.2.2.1 R) e := by
  rw [point_signal]; simp [dot]

theorem diagonal_test (z : ℝ) (hz : 1 ≤ z) :
    ∃ C : ℝ, 0<C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z) (h : Fin H), 2 ≤ H →
      (∑ x ∈ s.good h, s.Q.weight x*|s.deltaCol x (s.col x)|) ≤
        C*s.ε*s.P.mass/((s.R/8)*s.R^(z-2)) := by
  obtain ⟨C,hC,hbudget⟩ := family_budget z hz
  refine ⟨C,hC,?_⟩
  intro H B q f r N k _ _ _ s h hH
  have hR := s.hR
  have hr : 0 < s.R := by linarith
  let t := s.R/16
  let K := s.R^2+t^2
  let c := fun j : Fin B => signal (f:=f) (d:=r+1) (N:=N) (spike j s.R) 0 0
  let v := fun j : Fin B => signal (f:=f) (d:=r+1) (N:=N) (spike j 1) 0 0
  have ht : 0<t := by dsimp [t]; positivity
  have hn (j : Fin B) (a : ℝ) : normSq (c j+a • v j)=(s.R+a)^2 := by
    rw [normSq_add,normSq_smul,dot_smul_right]
    dsimp only [c,v]
    rw [col_unit,col_unit,col_pair,dot_spike_right]
    simp [spike]; ring
  obtain ⟨F⟩ := make_flat_family (origin s.T h) (CoarseInput.reserveVector s.res) c v K t 0 (fun _ => s.R)
    (CoarseInput.reserve_unit _ s.hres) ht.le (fun _ => signal_reserve _ _ _ _) (fun _ => signal_reserve _ _ _ _)
    (fun j => by dsimp only [K,c]; rw [col_unit]; linarith [sq_nonneg t])
    (fun j => by rw [hn]; dsimp only [K]; linarith)
    (fun j => by rw [hn]; dsimp only [K]; linarith)
  have hk : H*B+3*Fintype.card (Fin B) ≤ k := by
    rw [Fintype.card_fin]
    have hh := Nat.mul_le_mul_right B hH
    have hh' := s.hk
    omega
  have hh := hbudget s h c v K t 0 (fun _ => s.R) F ht hk
    (by dsimp [K,t]; nlinarith only [sq_nonneg s.R])
    (fun _ => by rw [abs_of_pos hr]; dsimp [K,t]; nlinarith only [sq_nonneg s.R])
    (fun j => by dsimp [K,c,t]; rw [col_unit]; linarith)
    s.col (by
      intro x hx l; simp only [c,col_at,dot_spike_right]
      exact mul_le_mul_of_nonneg_right (column_owner s.T s.R hr x l) hr.le)
    (by
      intro a; refine ⟨a.2.1,?_⟩
      intro l; simp only [c,v,input_col,dot_spike_right,mul_one,sub_zero,column_max_abs0]
      by_cases he : l=a.2.1
      · simp [he,spike]
      · simp [spike,he,abs_of_pos hr,t]; nlinarith only [sq_nonneg s.R])
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  simp only [v,col_at,dot_spike_right,mul_one,sub_zero,column_max_abs0] at hh
  simp only [deltaCol,Pi.sub_apply,spike,ite_true]
  rwa [show s.R/8=2*t by dsimp only [t]; ring]

theorem signed_test (z : ℝ) (hz : 1 ≤ z) :
    ∃ C : ℝ, 0<C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z) (h : Fin H) (σ : Fin q → Fin B → Bool), (B:ℝ) ≤ s.R^2 →
      (∑ x ∈ s.good h, s.Q.weight x*max (|dot (parts x).col (signVec (σ (s.row x)))|-s.R) 0) ≤
        C*s.ε*s.P.mass/((1/32)*s.R^(z-2)) := by
  obtain ⟨C,hC,hbudget⟩ := row_tests z hz
  refine ⟨C,hC,?_⟩
  intro H B q f r N k _ _ _ s h σ hB
  have hR := s.hR
  have hr : 0 < s.R := by linarith
  have hB' := Real.sqrt_le_iff.mpr ⟨hr.le,hB⟩
  have hh := hbudget s h (fun i => signal (signVec (σ i)) 0 0) (fun _ => 0) (1/64) s.R (sqrt B)
    (by norm_num) hr.le (sqrt_nonneg _) (by linarith)
    (by nlinarith only [mul_nonneg hr.le (show 0≤s.R-1 by linarith)])
    (fun _ => by simp only [abs_zero,mul_zero]; positivity)
    (fun i => by rw [normSq,col_pair,← normSq,sign_norm,Real.sq_sqrt (Nat.cast_nonneg _)])
    (fun _ => signal_reserve _ _ _ _)
    (by
      intro a l; simp only [input_col,sub_zero,dot_comm (spike _ _),dot_spike_right,abs_mul]
      have hsign : |signVec (σ l) a.2.1|=1 := by cases he : σ l a.2.1 <;> simp [signVec,he,cubeSign]
      simp [hsign,abs_of_pos hr,hr.le])
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  simp only [col_at,sub_zero] at hh
  norm_num only [show (2:ℝ)*(1/64)=1/32 by norm_num] at hh
  exact hh

private def flipped (b : Bool) (a : Fin 4) := if a=0 then !b else b

private theorem flipped_sign (b : Bool) (a : Fin 4) :
    cubeSign (flipped b a)=quarterFlip a*cubeSign b := by
  by_cases ha : a=0 <;> cases b <;> simp [flipped,quarterFlip,cubeSign,ha]

private theorem signed_offset {B : ℕ} (E : Euclidean B) (j : Fin B) (R : ℝ) (σ : Fin B → Bool) :
    cubeSign (σ j)*dot (E-spike j R) (signVec σ) ≤ |dot E (signVec σ)|-R := by
  rw [dot_comm (E-spike j R),dot_sub_right,dot_comm _ E,dot_spike_right]
  cases he : σ j
  · simp only [signVec,he,cubeSign,Bool.false_eq_true,if_false,neg_one_mul,one_mul]
    linarith only [neg_le_abs (dot E (signVec σ))]
  · simp only [signVec,he,cubeSign,if_true,one_mul]
    linarith only [le_abs_self (dot E (signVec σ))]

theorem signed_column_error (z : ℝ) (hz : 1 ≤ z) :
    ∃ C : ℝ, 0<C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z) (h : Fin H) (σ : Fin q → Fin B → Bool), 2≤H → (B:ℝ) ≤ s.R^2 →
      (∑ x ∈ s.good h, s.Q.weight x*|dot (s.deltaCol x) (signVec (σ (s.row x)))|) ≤
        C*s.ε*s.P.mass/s.R^(z-2) := by
  classical
  obtain ⟨C,hC,htest⟩ := signed_test z hz
  obtain ⟨D,hD,hdiag⟩ := diagonal_test z hz
  refine ⟨256*C+24*D,by positivity,?_⟩
  intro H B q f r N k _ _ _ s h σ hH hB
  let a := fun (x : Space B f (r+1) N) (l : Fin B) =>
    cubeSign (σ (s.row x) (s.col x))*cubeSign (σ (s.row x) l)*s.deltaCol x l
  have hd (x) : a x (s.col x)=s.deltaCol x (s.col x) := by
    dsimp only [a]; rw [← sq,cubeSign_sq,one_mul]
  have hs (x) : |∑ l, a x l|=|dot (s.deltaCol x) (signVec (σ (s.row x)))| := by
    have he : (∑ l, a x l)=cubeSign (σ (s.row x) (s.col x))*dot (s.deltaCol x) (signVec (σ (s.row x))) := by
      rw [dot,mul_sum]; apply sum_congr rfl; intro l _; dsimp [a,signVec]; ring
    rw [he,abs_mul]; cases hh : σ (s.row x) (s.col x) <;> simp [cubeSign]
  have hf (ξ : Fin B → Fin 4) (x) :
      (∑ l, quarterFlip (ξ (s.col x))*quarterFlip (ξ l)*a x l) =
        cubeSign (flipped (σ (s.row x) (s.col x)) (ξ (s.col x)))*
        dot (s.deltaCol x) (signVec (fun l => flipped (σ (s.row x) l) (ξ l))) := by
    rw [dot,mul_sum]; apply sum_congr rfl; intro l _
    dsimp only [signVec,a]; rw [flipped_sign,flipped_sign]; ring
  have hh := column_flatness (s.good h) s.Q.weight (fun x _ => s.Q.nonneg x) s.col a
    (by simpa only [hd] using hdiag s h hH)
    (fun ξ => (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
      (max_le_max_right 0 ((hf ξ x).le.trans (signed_offset (parts x).col (s.col x) s.R
        (fun l => flipped (σ (s.row x) l) (ξ l))))) (s.Q.nonneg x))).trans
        (htest s h (fun i l => flipped (σ i l) (ξ l)) hB))
  simp only [hs] at hh
  have hR := s.hR
  have hr : 0<s.R := by linarith
  have hp : 0<s.R^(z-2) := by positivity
  have hn := s.P.mass_nonneg
  have hε := s.hε
  apply hh.trans
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg hD.le hn) (show 0≤s.R-1 by linarith)]

end CapacitatedCoresets.FineCloud.Context
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset

def maxScore {I : Type*} [Fintype I] (a : I → ℝ) := -finiteMin (fun i : Option I => i.elim 0 (fun j => -a j))

theorem maxScore_le {I : Type*} [Fintype I] (a : I → ℝ) {b : ℝ} (h : 0 ≤ b) (ha : ∀ i, a i ≤ b) :
    maxScore a ≤ b := by
  apply neg_le.mp
  apply le_finiteMin; intro i
  cases i with
  | none => exact neg_nonpos.mpr h
  | some i => exact neg_le_neg (ha i)

theorem maxScore_zero_le {I : Type*} [Fintype I] (a : I → ℝ) : 0 ≤ maxScore a := by
  have hh := finiteMin_le (fun i : Option I => i.elim (0:ℝ) (fun j => -a j)) none
  change _ ≤ 0 at hh; exact neg_nonneg.mpr hh

theorem le_maxScore {I : Type*} [Fintype I] (a : I → ℝ) (i : I) : a i ≤ maxScore a := by
  have h := finiteMin_le (fun i : Option I => i.elim (0:ℝ) (fun j => -a j)) (some i)
  change _ ≤ -a i at h; dsimp [maxScore]; linarith

theorem maxScore_change {I : Type*} [Fintype I] (a b : I → ℝ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i, |a i-b i| ≤ e) : |maxScore a-maxScore b| ≤ e := by
  have h₁ := maxScore_le a (add_nonneg (maxScore_zero_le b) he)
    (fun i => by linarith only [(abs_le.mp (h i)).2,le_maxScore b i])
  have h₂ := maxScore_le b (add_nonneg (maxScore_zero_le a) he)
    (fun i => by linarith only [(abs_le.mp (h i)).1,le_maxScore a i])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem maxScore_winner {I : Type*} [Fintype I] (a : I → ℝ) (i : I) (h : ∀ l, l≠i → a l ≤ a i) :
    maxScore a = max (a i) 0 := by
  apply le_antisymm (maxScore_le _ (le_max_right _ _) (fun l => ?_)) (max_le (le_maxScore a i) (maxScore_zero_le a))
  by_cases he : l=i
  · exact he ▸ le_max_left _ _
  · exact (h l he).trans (le_max_left _ _)

theorem dot_unit_diff {D : ℕ} (a b v : Euclidean D) (hv : normSq v=1) :
    |dot a v-dot b v| ≤ sqrt (normSq (a-b)) := by
  have ht := measurement_dot_bound (a-b) v (sqrt_nonneg (normSq (a-b))) zero_le_one
    (by rw [Real.sq_sqrt (normSq_nonneg _)]) (by simp [hv])
  rw [dot_comm (a-b) v,dot_sub_right,dot_comm v a,dot_comm v b] at ht
  simpa using ht

theorem corrected_winner {B q f d : ℕ} (R s c : ℝ) (hR : 0 ≤ R) (hs : 0 ≤ s)
    (hs' : s ≤ 1/64) (hc : 0 ≤ c) (hc' : c ≤ 1/64) (E : Euclidean B) (U : Euclidean d)
    (hE : colSize E ≤ 4*R) (hU : normSq U ≤ c^2) (rows : Fin q → Euclidean f)
    (hrows : ∀ i, normSq (rows i)=1) (hsep : ∀ i l, i≠l → dot (rows i) (rows l) ≤ 1/2)
    (σ : Fin q → Fin B → Bool) (v : Fin q → Euclidean d) (hv : ∀ i, normSq (v i)=1) (i : Fin q) :
    maxScore (fun l => affine R s E (rows i) U (rows l) (σ l) (v l)) =
      max (affine R s E (rows i) U (rows i) (σ i) (v i)) 0 := by
  apply maxScore_winner; intro l hl
  have hc₁ (l : Fin q) : |dot E (signVec (σ l))| ≤ 4*R := (signed_col_size E _).trans hE
  have hc₂ (l : Fin q) : |dot U (v l)| ≤ c := by
    simpa using measurement_dot_bound U (v l) hc zero_le_one hU (by simp [hv])
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hc₁ l)).2 hs
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (hc₁ i)).1 hs
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp (hc₂ l)).2 hR
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp (hc₂ i)).1 hR
  dsimp only [affine]
  rw [show dot (rows i) (rows i)=1 from hrows i]
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left (hsep i l (Ne.symm hl)) hR,
    mul_le_mul_of_nonneg_right hs' hR,mul_le_mul_of_nonneg_right hc' hR,hR]

theorem replace_projections {B q f d : ℕ} (R s c : ℝ) (hR : 0 ≤ R) (hs : 0 ≤ s)
    (hs' : s ≤ 1/64) (hc : 0 ≤ c) (hc' : c ≤ 1/64) (E : Euclidean B) (F : Euclidean f)
    (U u : Euclidean d) (hE : colSize E ≤ 4*R) (hu : normSq u ≤ c^2) (rows : Fin q → Euclidean f)
    (hrows : ∀ i, normSq (rows i)=1) (hsep : ∀ i l, i≠l → dot (rows i) (rows l) ≤ 1/2)
    (σ : Fin q → Fin B → Bool) (dirs : Fin q → Euclidean d) (hv : ∀ i, normSq (dirs i)=1)
    (i : Fin q) (j : Fin B) :
    let actual := maxScore (fun l => affine R s E F U (rows l) (σ l) (dirs l))
    let final := max (affine R s (spike j R) (rows i) u (rows i) (σ i) (dirs i)) 0
    |actual-final| ≤ 2*R*(sqrt (normSq (F-rows i))+sqrt (normSq (U-u)))+
      2*s*|dot (E-spike j R) (signVec (σ i))| := by
  intro actual final
  let corr := fun l => affine R s E (rows i) u (rows l) (σ l) (dirs l)
  let E₀ := 2*R*(sqrt (normSq (F-rows i))+sqrt (normSq (U-u)))
  have he : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have h₁ : |actual-maxScore corr| ≤ E₀ := by
    apply maxScore_change _ _ he; intro l
    have h₁ := dot_unit_diff F (rows i) (rows l) (hrows l)
    have h₂ := dot_unit_diff U u (dirs l) (hv l)
    dsimp only [corr,affine,E₀]; apply abs_le.mpr
    constructor <;> linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 hR,
      mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 hR,mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 hR,
      mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 hR]
  have hh := corrected_winner R s c hR hs hs' hc hc' E u hE hu rows hrows hsep σ dirs hv i
  change maxScore corr=max (corr i) 0 at hh
  let m := affine R s (spike j R) (rows i) u (rows i) (σ i) (dirs i)
  have hc₁ : corr i-m=2*s*dot (E-spike j R) (signVec (σ i)) := by
    rw [dot_comm (E-spike j R),dot_sub_right,dot_comm _ E,dot_comm _ (spike j R)]
    dsimp [corr,m,affine]; ring
  have hmax : |max (corr i) 0-max m 0| ≤ |corr i-m| := by
    rcases le_total 0 (corr i) with h | h <;> rcases le_total 0 m with g | g <;>
      simp [max_eq_left,max_eq_right,h,g,abs_of_nonneg,abs_of_nonpos] <;> grind [abs_le]
  have h₂ : |maxScore corr-final| ≤ 2*s*|dot (E-spike j R) (signVec (σ i))| := by
    rw [hh]; change |max (corr i) 0-max m 0| ≤ _
    rw [hc₁,abs_mul,abs_of_nonneg (show 0 ≤ 2*s by positivity)] at hmax
    exact hmax
  exact (abs_sub_le actual (maxScore corr) final).trans (add_le_add h₁ h₂)

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset
open CoarseInput (origin)

theorem min_of_score {I : Type*} [Fintype I] (β : ℝ) (a : I → ℝ) :
    finiteMin (fun i : Option I => i.elim β (fun j => β-a j)) = β-maxScore a := by
  let m := fun i : Option I => i.elim 0 (fun j => -a j)
  let k := fun i : Option I => i.elim β (fun j => β-a j)
  have he (i) : k i=β+m i := by cases i <;> simp [k,m,sub_eq_add_neg]
  obtain ⟨i,hi⟩ := finiteMin_attained m
  change finiteMin k = β-(-finiteMin m)
  apply le_antisymm
  · have hh := finiteMin_le k i; rw [he,hi] at hh; linarith
  · apply le_finiteMin; intro i; rw [he]; linarith only [finiteMin_le m i]

def beta {B f d N H : ℕ} (T R s : ℝ) (h : Fin H) (x : Space B f d N) :=
  ((parts x).axis-T*h)^2+normSq (parts x).col+normSq (parts x).row+normSq (parts x).cloud+
    normSq (parts x).reserve+gammaSq B R s

def gain (α β S : ℝ) := β^α-(β-S)^α

theorem representative_response {H q B f d N : ℕ} (T R s z : ℝ) (h : Fin H) (rows : Fin q → Euclidean f)
    (hrows : ∀ i, normSq (rows i)=1) (w : Euclidean N) (hw : normSq w=1) (hΓ : 0 ≤ gammaSq B R s)
    (σ : Fin q → Fin B → Bool) (dirs : Fin q → Euclidean d) (hv : ∀ i, normSq (dirs i)=1)
    (x : Space B f d N) (hx : dot x (CoarseInput.reserveVector w)=0) :
    labeledDistance (base T R s h w) x^z-labeledDistance (measuring T R s h rows w σ dirs) x^z =
    gain (z/2) (beta T R s h x)
      (maxScore (fun i => affine R s (parts x).col (parts x).row (parts x).cloud (rows i) (σ i) (dirs i))) := by
  let β := beta T R s h x
  let v := fun i => affine R s (parts x).col (parts x).row (parts x).cloud (rows i) (σ i) (dirs i)
  let C := measuring T R s h rows w σ dirs
  have hp : dot (parts x).reserve w=0 := (reserve_dot x w).symm.trans hx
  have hbase : squaredDistance x (base T R s h w ())=β := by
    conv_lhs => rw [← assemble x]
    exact base_square T R s h w hw hΓ _ _ _ _ _ hp
  have hc (j : Option (Fin q)) : squaredDistance x (C j)=j.elim β (fun i => β-v i) := by
    cases j with
    | none => exact hbase
    | some i =>
      have hh := measuring_square T R s h rows w σ dirs i (hrows i) (hv i) hw hΓ
        (parts x).axis (parts x).col (parts x).row (parts x).cloud (parts x).reserve hp
      rw [assemble,hbase] at hh
      exact hh
  obtain ⟨l,hl⟩ := finiteMin_attained (fun i : Unit => squaredDistance x (base T R s h w i))
  change _-labeledDistance C x^z=_
  rw [label_power,label_power,← hl,hbase]
  simp_rw [hc]
  rw [min_of_score]
  rfl

theorem final_score {B f d : ℕ} (R s c : ℝ) (hR : 0 ≤ R) (hc : 0 ≤ c) (hc' : c ≤ 2*s)
    (row : Euclidean f) (hrow : normSq row=1) (u v : Euclidean d) (hu : normSq u ≤ c^2)
    (hv : normSq v=1) (σ : Fin B → Bool) (j : Fin B) :
    max (affine R s (spike j R) row u row σ v) 0 =
      if σ j then 2*R*max (dot u v) 0 else 0 := by
  have ht : |dot u v| ≤ c := by simpa using measurement_dot_bound u v hc zero_le_one hu (by simp [hv])
  rw [affine,dot_comm (spike j R),dot_spike_right,show dot row row=1 from hrow]
  dsimp only [signVec]
  cases hh : σ j with
  | false =>
    simp only [cubeSign,Bool.false_eq_true,if_false]
    apply max_eq_right
    linarith only [mul_le_mul_of_nonneg_left ((abs_le.mp ht).2.trans hc') hR]
  | true =>
    simp only [cubeSign,if_true]
    rw [show 2*s*(1*R)+2*R*1+2*R*dot u v-2*R*(1+s)=2*R*dot u v by ring,
      mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2*R),mul_zero]

theorem gain_final {α R β : ℝ} {d : ℕ} (b : Bool) (u v : Euclidean d) :
    gain α β (if b then 2*R*max (dot u v) 0 else 0) =
      if b then positiveKernel α R β u v else 0 := by
  cases b <;> simp [gain,positiveKernel]

theorem gain_lipschitz {z : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ R β x y : ℝ, 0 < R →
    R^2/2 ≤ β-x → β-x ≤ 9*R^2 → R^2/2 ≤ β-y → β-y ≤ 9*R^2 →
    |gain (z/2) β x-gain (z/2) β y| ≤ C*R^(z-2)*|x-y| := by
  obtain ⟨C,hC,hreg⟩ := cell_power_lipschitz (z/2)
  refine ⟨C,hC,?_⟩
  intro R β x y hR hx hx' hy hy'
  let r := R^2
  have hr : 0 < r := sq_pos_of_pos hR
  have h₁ (v : ℝ) (hh : R^2/2 ≤ β-v) (hh' : β-v ≤ 9*R^2) : (β-v)/r ∈ Set.Icc (1/2:ℝ) 9 :=
    ⟨(le_div_iff₀ hr).mpr (by dsimp only [r]; linarith),(div_le_iff₀ hr).mpr hh'⟩
  have hp := hreg _ (h₁ x hx hx') _ (h₁ y hy hy')
  have hre (v : ℝ) (hv : 0 ≤ v) : r^(z/2)*(v/r)^(z/2)=v^(z/2) := by
    rw [Real.div_rpow hv hr.le]; field_simp [(Real.rpow_pos_of_pos hr (z/2)).ne']
  have hscale : r^(z/2)/r=R^(z-2) := by
    dsimp only [r]; rw [← Real.rpow_natCast_mul hR.le,Real.rpow_sub hR,Real.rpow_two]; congr 2; push_cast; ring
  have he := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hr.le (z/2))
  rw [← abs_of_nonneg (Real.rpow_nonneg hr.le (z/2)),← abs_mul,mul_sub,
    hre _ (by linarith [hr]),hre _ (by linarith [hr])] at he
  rw [abs_of_nonneg (Real.rpow_nonneg hr.le _),← sub_div,abs_div,abs_of_pos hr] at he
  dsimp only [gain]
  rw [show β^(z/2)-(β-x)^(z/2)-(β^(z/2)-(β-y)^(z/2))=-((β-x)^(z/2)-(β-y)^(z/2)) by ring,abs_neg]
  rw [show β-x-(β-y)= -(x-y) by ring,abs_neg] at he
  rw [← hscale]; exact he.trans_eq (by ring)

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Real Finset

theorem clipped_projection_flatness {Y : Type*} (r : ℕ) (s : Finset Y) (w : Y → ℝ)
    (hw : ∀ y ∈ s, 0 ≤ w y) (u : Y → Euclidean (r+1)) {δ E : ℝ}
    (hclip : ∀ y ∈ s, 2*δ*(sqrt 3*sqrt (r+1:ℕ)) ≤ sqrt (normSq (u y)))
    (htest : ∀ v : Euclidean (r+1), normSq v = 1 →
      ∑ y ∈ s, w y*max (absProjection v (u y)-δ) 0 ≤ E) :
    ∑ y ∈ s, w y*sqrt (normSq (u y)) ≤ 2*(sqrt 3*sqrt (r+1:ℕ))*E := by
  classical
  let K := sqrt 3*sqrt (r+1:ℕ)
  have hK : 0 < K := by dsimp [K]; positivity
  let F := fun y (a : PatternIndex r) => max (absProjection (cubeRep r a) (u y)-δ) 0
  have hlow (y : Y) (hy : y ∈ s) : sqrt (normSq (u y)) ≤ 2*K*average (F y) := by
    have ha := (average_abs_projection_bounds r (u y)).1
    have h₁ := average_mono (fun a : PatternIndex r =>
      (le_max_left (absProjection (cubeRep r a) (u y)-δ) 0))
    have hsub : average (fun a : PatternIndex r => absProjection (cubeRep r a) (u y)-δ) =
        average (fun a : PatternIndex r => absProjection (cubeRep r a) (u y))-δ := by
      simp only [sub_eq_add_neg,average_add,average_const]
    rw [hsub] at h₁
    change _ ≤ average (F y) at h₁
    have h₂ := (div_le_iff₀ hK).mp ha
    have h₃ := mul_le_mul_of_nonneg_left h₁ hK.le
    have h₄ : 2*δ*K ≤ sqrt (normSq (u y)) := hclip y hy
    linarith only [h₂,h₃,h₄]
  have HB : average (fun a : PatternIndex r => ∑ y ∈ s, w y*F y a) ≤ E := by
    simpa only [average_const] using
      (average_mono (fun a : PatternIndex r => htest (cubeRep r a) (cubeRep_normSq r a)))
  have heq : (∑ y ∈ s, w y*average (F y)) =
      average (fun a : PatternIndex r => ∑ y ∈ s, w y*F y a) := by
    simp only [average, ← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
  calc
    _ ≤ (2*K)*(∑ y ∈ s, w y*average (F y)) := by
      rw [mul_sum]; apply sum_le_sum; intro y hy
      have h := mul_le_mul_of_nonneg_left (hlow y hy) (hw y hy)
      linarith only [h]
    _ ≤ _ := by rw [heq]; exact mul_le_mul_of_nonneg_left HB (by positivity)

theorem cloud_projection_flatness {Y : Type*} (r : ℕ) (s : Finset Y) (w : Y → ℝ)
    (hw : ∀ y ∈ s, 0 ≤ w y) (u : Y → Euclidean (r+1)) {δ c₀ E : ℝ}
    (hc : 0 ≤ c₀) (hδ : δ ≤ c₀/(100*(r+1:ℕ))) (hδ₀ : 0 ≤ δ)
    (htest : ∀ v : Euclidean (r+1), normSq v = 1 →
      ∑ y ∈ s, w y*max (absProjection v (u y)-δ) 0 ≤ E) :
    ∑ y ∈ s.filter (fun y => c₀ < sqrt (normSq (u y))), w y*sqrt (normSq (u y)) ≤
      2*(sqrt 3*sqrt (r+1:ℕ))*E := by
  classical
  let d : ℝ := r+1
  have hd : 1 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hD : sqrt (r+1:ℕ) ≤ d := by
    apply Real.sqrt_le_iff.mpr
    push_cast; exact ⟨by linarith,by change d ≤ d^2; nlinarith [mul_nonneg (by linarith : 0 ≤ d) (sub_nonneg.mpr hd)]⟩
  have h3 : sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hmul := (le_div_iff₀ (by positivity : 0 < (100:ℝ)*(r+1:ℕ))).mp hδ
  apply clipped_projection_flatness (δ:=δ) (E:=E) r _ w (fun y hy => hw y (mem_filter.mp hy).1) u
  · intro y hy
    have hb := mul_le_mul h3 hD (sqrt_nonneg _) (by norm_num)
    have h := mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hδ₀)
    push_cast at hmul
    dsimp only [d] at h
    linarith [mul_nonneg hδ₀ (show (0:ℝ) ≤ r+1 by positivity),(mem_filter.mp hy).2]
  · intro v hv
    apply le_trans _ (htest v hv)
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro y hy _
    exact mul_nonneg (hw y hy) (le_max_right _ _)

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud.Context
open Real Finset

private theorem dot0 {d : ℕ} (v : Euclidean d) : dot v 0=0 := by simp [dot]
private theorem ns0 (d : ℕ) : normSq (0:Euclidean d)=0 := by simp [normSq,dot]

private theorem max_abs0 (a : ℝ) : max |a| 0=|a| := max_eq_left (abs_nonneg _)

private theorem unit_pair {d : ℕ} {u v : Euclidean d} (hu : normSq u=1) (hv : normSq v=1) :
    |dot u v| ≤ 1 := by
  simpa using measurement_dot_bound u v zero_le_one zero_le_one (by simp [hu]) (by simp [hv])

theorem row_projection_test (z : ℝ) (hz : 1 ≤ z) :
    ∃ C : ℝ, 0<C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z) (h : Fin H) (v : Euclidean f), normSq v=1 →
      (∑ x ∈ s.good h, s.Q.weight x*absProjection v ((parts x).row-s.rows (s.row x))) ≤
        C*s.ε*s.P.mass/((s.R/8)*s.R^(z-2)) := by
  obtain ⟨C,hC,htest⟩ := row_tests z hz
  refine ⟨C,hC,?_⟩
  intro H B q f r N k _ _ _ s h v hv
  have hR := s.hR
  have hp : 0<s.R := by linarith
  let b := fun i => dot (s.rows i) v
  have hb (i) : |b i| ≤ 1 := unit_pair (s.hrow i) hv
  have hh := htest s h (fun _ => signal 0 v 0) b (s.R/16) 0 1 (by positivity) le_rfl zero_le_one
    (by linarith) (by nlinarith [sq_nonneg s.R])
    (fun i => by nlinarith only [mul_le_mul_of_nonneg_left (hb i) hp.le,mul_nonneg hp.le (show 0≤s.R-1 by linarith)])
    (fun _ => by simp [signal_norm,ns0,hv])
    (fun _ => signal_reserve _ _ _ _)
    (by
      intro a l
      simp only [point_signal]
      have hb₁ := hb a.1
      have hb₂ := hb l
      have he : |dot (s.rows a.1) v-b l| ≤ 2 :=
        by have h := abs_sub (dot (s.rows a.1) v) (b l); change |dot (s.rows a.1) v| ≤ 1 at hb₁; linarith only [h,hb₁,hb₂]
      simp only [dot0,zero_add,add_zero,sub_zero,max_abs0]
      constructor
      · rintro rfl; simp [b]
      · nlinarith only [mul_le_mul_of_nonneg_left he hp.le,hp.le])
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  simp only [signal_relative,dot0,zero_add,add_zero,sub_zero,max_abs0,b] at hh
  simp_rw [absProjection,dot_sub_right,dot_comm v] 
  rwa [show s.R/8=2*(s.R/16) by ring]

theorem cloud_projection_test (z : ℝ) (hz : 1 ≤ z) :
    ∃ C : ℝ, 0<C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z) (h : Fin H) (v : Euclidean (r+1)), normSq v=1 →
      (∑ x ∈ s.good h, s.Q.weight x*max (absProjection v (parts x).cloud-s.δ) 0) ≤
        C*s.ε*s.P.mass/((s.R/8)*s.R^(z-2)) := by
  obtain ⟨C,hC,htest⟩ := row_tests z hz
  refine ⟨C,hC,?_⟩
  intro H B q f r N k _ _ _ s h v hv
  have hR := s.hR
  have hp : 0<s.R := by linarith
  have hδ := s.hδ
  have hδ' := s.hδ'
  have hh := htest s h (fun _ => signal 0 0 v) (fun _ => 0) (s.R/16) s.δ 1 (by positivity) hδ zero_le_one
    (by linarith) (by nlinarith only [mul_le_mul_of_nonneg_left (show s.δ≤s.R by linarith) hp.le])
    (fun _ => by simp only [abs_zero,mul_zero]; positivity)
    (fun _ => by simp [signal_norm,ns0,hv])
    (fun _ => signal_reserve _ _ _ _)
    (by
      intro a l
      have hh := unit_pair (cubeRep_normSq r a.2.2.1) hv
      have he : |orient s.δ a.2.2.2|=s.δ := by cases a.2.2.2 <;> simp [orient,abs_of_nonneg hδ]
      have he' := mul_le_mul_of_nonneg_left hh hδ
      simp only [point_signal,dot0,zero_add,sub_zero,dot_smul_left,abs_mul,he]
      rw [max_eq_right (by linarith only [he' ] : s.δ*|dot (cubeRep r a.2.2.1) v|-s.δ ≤ 0)]
      simp [hp.le])
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  simp only [signal_relative,dot0,zero_add,sub_zero] at hh
  simp_rw [absProjection,dot_comm v]
  rwa [show s.R/8=2*(s.R/16) by ring]

theorem row_movement (z : ℝ) (hz : 1 ≤ z) :
    ∃ C : ℝ, 0<C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q (f+1) r N k z) (h : Fin H),
      (∑ x ∈ s.good h, s.Q.weight x*sqrt (normSq ((parts x).row-s.rows (s.row x)))) ≤
        2*(sqrt 3*sqrt (f+1:ℕ))*(C*s.ε*s.P.mass/((s.R/8)*s.R^(z-2))) := by
  obtain ⟨C,hC,hrow⟩ := row_projection_test z hz
  refine ⟨C,hC,?_⟩
  intro H B q f r N k _ _ _ s h
  apply clipped_projection_flatness (δ:=0) f (s.good h) s.Q.weight (fun x _ => s.Q.nonneg x)
    (fun x => (parts x).row-s.rows (s.row x))
  · intros; simp
  · intro v hv; simpa only [sub_zero,absProjection,max_abs0] using hrow s h v hv

theorem cloud_movement (z : ℝ) (hz : 1 ≤ z) :
    ∃ C : ℝ, 0<C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z) (h : Fin H) (c : ℝ), 0≤c → s.δ≤c/(100*(r+1:ℕ)) →
      (∑ x ∈ (s.good h).filter (fun x => c<sqrt (normSq (parts x).cloud)), s.Q.weight x*sqrt (normSq (parts x).cloud)) ≤
        2*(sqrt 3*sqrt (r+1:ℕ))*(C*s.ε*s.P.mass/((s.R/8)*s.R^(z-2))) := by
  obtain ⟨C,hC,hcloud⟩ := cloud_projection_test z hz
  refine ⟨C,hC,?_⟩
  intro H B q f r N k _ _ _ s h c hc hδ
  exact cloud_projection_flatness r (s.good h) s.Q.weight (fun x _ => s.Q.nonneg x)
    (fun x => (parts x).cloud) hc hδ s.hδ (hcloud s h)

end CapacitatedCoresets.FineCloud.Context
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud.Context
open Real Finset
open CoarseInput (anchor origin reserveVector)
variable {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
variable (s : Context H B q f r N k 2)

private def anc (p : Fin H × Fin B) : Space B f (r+1) N := anchor s.T s.R p.1 p.2
private def baseA (p : Fin H × Fin B) := anc s p + reserveVector s.res
private def testA (l : Fin B) (p : (Fin H × Fin B) × Bool) :=
  anc s p.1 + (if p.2 then (1:ℝ) else -1) • signal (f:=f) (d:=r+1) (N:=N) (spike l 1) 0 0

private theorem shift_sq {d : ℕ} (x a v : Euclidean d) :
    squaredDistance x (a+v)=squaredDistance x a+normSq v-2*(dot x v-dot a v) := by
  rw [squaredDistance_eq,squaredDistance_eq,normSq_add,dot_add_right]; ring

private theorem anc_res (p : Fin H × Fin B) : dot (anc s p) (reserveVector s.res)=0 := by
  rw [anc,anchor,reserveVector,dot_toCoordinates]; simp [CoarseInput.coords,dot,Fintype.sum_sum_type]

private theorem baseA_sq (x : Space B f (r+1) N) (hx : dot x (reserveVector s.res)=0)
    (p : Fin H × Fin B) : squaredDistance x (baseA s p)=squaredDistance x (anc s p)+1 := by
  rw [baseA,shift_sq,CoarseInput.reserve_unit _ s.hres,hx,anc_res]; ring

private theorem testA_sq (x : Space B f (r+1) N) (l : Fin B) (p : Fin H × Fin B) (b : Bool) :
    squaredDistance x (testA s l (p,b))=squaredDistance x (anc s p)+1-
      2*(if b then 1 else -1)*((parts x).col l-spike p.2 s.R l) := by
  let v := signal (f:=f) (d:=r+1) (N:=N) (spike l 1) 0 0
  have h₁ : normSq v=1 := by dsimp only [v]; rw [signal_norm,show normSq (spike l 1)=(1:ℝ)^2 from spike_norm_sq _ _]; simp [normSq,dot]
  have h₂ : dot x v=(parts x).col l := by dsimp only [v]; rw [signal_dot,dot_spike_right]; simp [dot]
  have h₃ : dot (anc s p) v=spike p.2 s.R l := by
    dsimp only [v]; rw [anc,anchor_blocks (f:=f) (d:=r+1),signal,blocks,blocks,dot_toCoordinates]
    simp only [CoarseInput.coords,dot,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    simp [spike,mul_ite,toCoordinates]
  dsimp only [testA]; rw [shift_sq]
  change _ + normSq ((_ : ℝ) • v)-2*(dot x (_ • v)-dot (anc s p) (_ • v))=_
  simp only [normSq_smul,dot_smul_right,h₁,h₂,h₃]
  cases b <;> simp <;> ring

private theorem owner_sq (x : Space B f (r+1) N) :
    let p := CoarseInput.owner (H:=H) s.T s.R x
    squaredDistance x (anc s p)=s.rho x^2 := by
  intro p
  have hh := congrArg (fun u : ℝ => u^2) (CoarseInput.owner_distance (H:=H) s.T s.R x)
  simpa only [p,anc,rho,euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _)] using hh

private theorem anchor_min (x : Space B f (r+1) N) (p : Fin H × Fin B) : s.rho x^2 ≤ squaredDistance x (anc s p) := by
  have hh := nearestDistance_le (CoarseInput.anchorQuery (H:=H) s.T s.R) x ((Fintype.equivFin (Fin H × Fin B)) p)
  change s.rho x ≤ _ at hh
  simp only [CoarseInput.anchorQuery,Equiv.symm_apply_apply] at hh
  have h := pow_le_pow_left₀ (nearestDistance_nonneg _ _) hh 2
  simpa only [anc,rho,euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _)] using h

private theorem baseA_min (x : Space B f (r+1) N) (hx : dot x (reserveVector s.res)=0) :
    labeledDistance (baseA s) x^2=s.rho x^2+1 := by
  rw [CoarseInput.labeled_square]
  simp_rw [baseA_sq s x hx]
  apply le_antisymm _ (le_finiteMin _ _ (fun p => by linarith only [anchor_min s x p]))
  exact (finiteMin_le _ (CoarseInput.owner (H:=H) s.T s.R x)).trans_eq (congrArg (·+1) (owner_sq s x))

private theorem testA_bound (x : Space B f (r+1) N) (l : Fin B) :
    labeledDistance (testA s l) x^2 ≤ s.rho x^2+1-2*|s.deltaCol x l| := by
  rw [CoarseInput.labeled_square]
  let p := CoarseInput.owner (H:=H) s.T s.R x
  let e := s.deltaCol x l
  have hh (b : Bool) := (finiteMin_le (fun i => squaredDistance x (testA s l i)) (p,b)).trans_eq (testA_sq s x l p b)
  change ∀ b : Bool, _ ≤ squaredDistance x (anc s p)+1-2*(if b then 1 else -1)*e at hh
  have he := owner_sq s x
  change squaredDistance x (anc s p)=_ at he
  change _ ≤ _-2*|e|
  by_cases hp : 0≤e
  · simpa only [if_true,he,abs_of_nonneg hp,mul_one] using hh true
  · have hn := hh false
    rw [he] at hn; change _ ≤ _-2*|e|
    rw [abs_of_neg (lt_of_not_ge hp)]; simpa using hn

private theorem input_col_eq (a : Labels H q B r) :
    (parts (point (N:=N) s.T s.R s.δ s.rows a)).col=spike a.2.2.1 s.R := by
  funext j
  simp [parts,point,blocks,CoarseInput.coords,fromCoordinates,toCoordinates]

private theorem input_test (a : Labels H q B r) (l : Fin B) :
    let x := point (N:=N) s.T s.R s.δ s.rows a
    labeledDistance (testA s l) x^2=1+s.δ^2+1 := by
  intro x
  let p : Fin H × Fin B := (a.1,a.2.2.1)
  have h₀ := s.hR
  have hc (i : Fin H × Fin B) (b : Bool) :
      squaredDistance x (testA s l (i,b)) = (s.T*a.1-s.T*i.1)^2+
        squaredDistance (spike a.2.2.1 s.R) (spike i.2 s.R)+(1+s.δ^2)+1-
        2*(if b then 1 else -1)*(spike a.2.2.1 s.R l-spike i.2 s.R l) := by
    rw [testA_sq,show (parts x).col=_ from input_col_eq s a,anc,shell_square _ _ _ _ s.hrow]
  rw [CoarseInput.labeled_square]
  apply le_antisymm ((finiteMin_le _ (p,true)).trans _) (le_finiteMin _ _ ?_)
  · rw [hc]; simp [p,squaredDistance]
  · rintro ⟨i,b⟩; rw [hc]
    have ht := sq_nonneg (s.T*(a.1:ℝ)-s.T*(i.1:ℝ))
    by_cases he : a.2.2.1=i.2
    · rw [he]; simp [squaredDistance]; linarith
    · have hs : squaredDistance (spike a.2.2.1 s.R) (spike i.2 s.R)=2*s.R^2 := by
        rw [squaredDistance_eq,dot_spike_right,show normSq (spike a.2.2.1 s.R)=s.R^2 from spike_norm_sq _ _,
          show normSq (spike i.2 s.R)=s.R^2 from spike_norm_sq _ _]
        simp [spike,Ne.symm he]; ring
      rw [hs]
      have hR := mul_nonneg (show 0≤s.R by linarith) (show 0≤s.R-2 by linarith)
      cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> simp only [spike] <;>
        split <;> split <;> linarith only [ht,hR,sq_nonneg s.R,h₀]

private theorem law_constant (g : Space B f (r+1) N → ℝ) (c : ℝ)
    (hg : ∀ a : Labels H q B r, g (point s.T s.R s.δ s.rows a)=c) :
    s.P.sum g=s.P.mass*c := by
  rw [← WeightedPointSet.sum_const]
  unfold P law
  rw [WeightedPointSet.weighted_family_sum,WeightedPointSet.weighted_family_sum]
  simp_rw [hg]

private theorem coordinate_budget (l : Fin B) :
    (∑ x ∈ s.Q.support, s.Q.weight x*|s.deltaCol x l|) ≤ 3*s.ε*s.P.mass := by
  have hδ := s.hδ'
  have hδ₀ := s.hδ
  have hn := s.P.mass_nonneg
  let L := 1+s.δ^2+1
  have hL : L≤3 := by dsimp [L]; nlinarith only [hδ,mul_nonneg hδ₀ (sub_nonneg.mpr hδ)]
  have hb := law_constant s (fun x => labeledDistance (baseA s) x^2) L (by
    intro a
    have hx := s.input_orth a.1 a
    rw [dot_comm,dot_sub_right,dot_comm _ (origin s.T a.1),CoarseInput.reserve_origin,sub_zero,dot_comm] at hx
    rw [baseA_min s _ hx,rho,shell _ _ _ _ s.hrow,Real.sq_sqrt (by positivity)])
  have ht := law_constant s (fun x => labeledDistance (testA s l) x^2) L (fun a => input_test s a l)
  have h₁ := labeled_coreset_query s.P s.Q (by norm_num : (0:ℝ)≤2) s.hcore (baseA s)
    (by have hh := s.hk; simp; omega)
  have h₂ := labeled_coreset_query s.P s.Q (by norm_num : (0:ℝ)≤2) s.hcore (testA s l)
    (by have hh := s.hk; simp; omega)
  simp only [Real.rpow_two,hb,ht] at h₁ h₂
  have hg : (∑ x ∈ s.Q.support, s.Q.weight x*(2*|s.deltaCol x l|)) ≤
      s.Q.sum (fun x => labeledDistance (baseA s) x^2)-s.Q.sum (fun x => labeledDistance (testA s l) x^2) := by
    rw [← WeightedPointSet.sum_sub]
    apply sum_le_sum; intro x hx; apply mul_le_mul_of_nonneg_left _ (s.Q.nonneg x)
    change _ ≤ labeledDistance (baseA s) x^2-labeledDistance (testA s l) x^2
    rw [baseA_min s x (s.horth x hx)]
    linarith only [testA_bound s x l]
  simp_rw [show ∀ a b : ℝ, a*(2*b)=2*(a*b) by intros; ring] at hg
  rw [← mul_sum] at hg
  linarith only [hg,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hn) s.hε.le]

theorem global_columns :
    (∑ x ∈ s.Q.support, s.Q.weight x*colSize (s.deltaCol x)) ≤ (B:ℝ)*(3*s.ε*s.P.mass) := by
  simp only [colSize,mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (fun l _ => coordinate_budget s l)).trans_eq (by simp)

end CapacitatedCoresets.FineCloud.Context
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset
open CoarseInput (origin)

theorem origin_blocks {H B f d N : ℕ} (T : ℝ) (h : Fin H) :
    origin (B:=B) (q:=Inner f d) (N:=N) T h=blocks (T*h) 0 0 0 0 := by
  unfold origin blocks
  congr 2
  funext i
  dsimp [toCoordinates]
  cases (Fintype.equivFin (Fin f ⊕ Fin d)).symm i <;> rfl

theorem gamma_bounds {B : ℕ} {R : ℝ} (hR : 512 ≤ R) (hB : (B:ℝ)≤R^2) :
    R^2 ≤ gammaSq B R (1/64) ∧ gammaSq B R (1/64) ≤ 3*R^2 := by
  dsimp only [gammaSq]
  constructor <;> nlinarith only [Nat.cast_nonneg (α:=ℝ) B,hB,hR,
    mul_nonneg (show 0≤R by linarith) (show 0≤R-4 by linarith),sq_nonneg R]

theorem query_radii {H B q f d N : ℕ} (T R : ℝ) (h : Fin H) (hR : 512≤R) (hB : (B:ℝ)≤R^2)
    (w : Euclidean N) (hw : normSq w=1) (rows : Fin q → Euclidean f) (hr : ∀ i, normSq (rows i)=1)
    (σ : Fin q → Fin B → Bool) (v : Fin q → Euclidean d) (hv : ∀ i, normSq (v i)=1) :
    (∀ j, euclideanDistance (origin T h) (base (B:=B) (f:=f) (d:=d) T R (1/64) h w j) ≤ 2*R) ∧
    (∀ j, euclideanDistance (origin T h) (measuring T R (1/64) h rows w σ v j) ≤ 2*R) := by
  have hΓ := gamma_bounds hR hB
  have hΓ₀ := (sq_nonneg R).trans hΓ.1
  have hb : euclideanDistance (origin T h) (base (B:=B) (f:=f) (d:=d) T R (1/64) h w ()) ≤ 2*R := by
    rw [euclideanDistance,origin_blocks (f:=f) (d:=d),base_square T R (1/64) h w hw hΓ₀ _ _ _ _ _ (by simp [dot])]
    simp only [sub_self,zero_pow (by decide : 2≠0),show ∀ n, normSq (0:Euclidean n)=0 by simp [normSq,dot],zero_add]
    apply Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩; nlinarith only [hΓ.2,sq_nonneg R]
  refine ⟨fun _ => hb,?_⟩
  intro j
  cases j with
  | none => exact hb
  | some i =>
    rw [euclideanDistance,origin_blocks (f:=f) (d:=d),measuring,blocks_square]
    simp only [sub_self,zero_pow (by decide : 2≠0),zero_add,squaredDistance_eq_normSq_sub,zero_sub,normSq_neg,
      normSq_smul,sign_norm,hr,hv,sub_self,show normSq (0:Euclidean N)=0 by simp [normSq,dot]]
    apply Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩; nlinarith only [hB,sq_nonneg R]

namespace Context
variable {H B q f r N k : ℕ} {z : ℝ} [NeZero H] [NeZero B] [NeZero q]
def raw (s : Context H B q f r N k z) (h : Fin H) (σ : Fin q → Fin B → Bool) (v : Fin q → Euclidean (r+1))
    (x : Space B f (r+1) N) := gain (z/2) (beta s.T s.R (1/64) h x)
      (maxScore (fun i => affine s.R (1/64) (parts x).col (parts x).row (parts x).cloud (s.rows i) (σ i) (v i)))

theorem raw_measurement (s : Context H B q f r N k z) (hz : 1≤z) (hB : (B:ℝ)≤s.R^2)
    (w : PatternIndex r → ℚ) (hw : ∀ a, s.w a=(w a:ℝ)) (h : Fin H) (σ : Fin q → Fin B → Bool)
    (v : Fin q → Euclidean (r+1)) (hv : ∀ i, normSq (v i)=1) :
    |(∑ x ∈ s.near h, s.Q.weight x*s.raw h σ v x)-
      ∑ i, ∑ j : Fin B, if σ i j then cellTarget r (z/2) s.R s.δ (level B s.R (1/64) s.δ) w (v i) else 0| ≤
      (2*(2^z+4^z)+5*z*2^(z-1)*2^z)*s.ε*s.P.mass := by
  have hR := s.hR
  have hδ := s.hδ'
  have hr : 0<s.R := by linarith
  have hT : 20*s.R ≤ s.T := (le_div_iff₀ s.hε).mpr (by nlinarith only [mul_le_mul_of_nonneg_left s.hε' hr.le,hr.le])
  let C := base (B:=B) (f:=f) (d:=r+1) s.T s.R (1/64) h s.res
  let D := measuring s.T s.R (1/64) h s.rows s.res σ v
  have ⟨hC,hD⟩ := query_radii s.T s.R h hR hB s.res s.hres s.rows s.hrow σ v hv
  have hΓ := (sq_nonneg s.R).trans (gamma_bounds s.hR hB).1
  have hp := local_pair_budget s.R s.δ z s.ε hz s.hε s.hε' s.rows s.hrow s.hδ (by linarith)
    (by linarith) s.hH s.w s.hw s.Q h C D (by have hh := s.hk; simp; omega) s.hcore hC hD
  have hl := law_pair s.T s.R s.δ z s.rows s.hrow s.hδ (by linarith) (by linarith) hT s.w s.hw h C D hC hD
  simp_rw [hw] at hl
  have he := law_cell_response s.T s.R (1/64) s.δ z hr.le (by norm_num) s.hδ (by linarith) (by linarith)
    s.rows s.hrow s.hsep s.res s.hres hΓ σ v hv h w
  change |(∑ x ∈ s.near h, s.Q.weight x*(labeledDistance C x^z-labeledDistance D x^z))-
    s.P.sum (fun x => labeledDistance (CoarseInput.replaceCopy s.T s.R h C) x^z-labeledDistance (CoarseInput.replaceCopy s.T s.R h D) x^z)| ≤ _ at hp
  change s.P.sum _ = _ at hl
  rw [hl] at hp
  change (∑ a : Fin q × Fin B × PatternIndex r × Bool, (w a.2.2.1:ℝ)/2*(labeledDistance C (point s.T s.R s.δ s.rows (h,a))^z-labeledDistance D (point s.T s.R s.δ s.rows (h,a))^z))=_ at he
  rw [he] at hp
  apply le_trans (le_of_eq _) hp
  congr 2
  apply sum_congr rfl; intro x hx
  have hx' := (mem_filter.mp hx).1
  rw [show s.raw h σ v x=labeledDistance C x^z-labeledDistance D x^z from
    (representative_response s.T s.R (1/64) z h s.rows s.hrow s.res s.hres hΓ σ v hv x (s.horth x hx')).symm]

end Context
end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud.Context
open Real Finset
open CoarseInput (anchor origin)
variable {H B q f r N k : ℕ} {z : ℝ} [NeZero H] [NeZero B] [NeZero q]
variable (s : Context H B q f r N k z)

def clipped (_s : Context H B q f r N k z) (c : ℝ) (x : Space B f (r+1) N) : Euclidean (r+1) :=
  if c<sqrt (normSq (parts x).cloud) then 0 else (parts x).cloud

theorem clipped_size {c : ℝ} (hc : 0≤c) (x : Space B f (r+1) N) : normSq (s.clipped c x) ≤ c^2 := by
  unfold clipped
  split_ifs with he
  · simp [normSq,dot,sq_nonneg]
  · exact (Real.sqrt_le_iff.mp (le_of_not_gt he)).2

def retained (h : Fin H) := (s.good h).filter (fun x => z≠2 ∨ colSize (s.deltaCol x)<s.R/2)

def radius (h : Fin H) (x : Space B f (r+1) N) :=
  if z=2 then level B s.R (1/64) s.δ else beta s.T s.R (1/64) h x

def measured (c : ℝ) (h : Fin H) (σ : Fin q → Fin B → Bool) (v : Fin q → Euclidean (r+1))
    (x : Space B f (r+1) N) :=
  if σ (s.row x) (s.col x) then positiveKernel (z/2) s.R (s.radius h x) (s.clipped c x) (v (s.row x)) else 0

def errRow (x : Space B f (r+1) N) := sqrt (normSq ((parts x).row-s.rows (s.row x)))
def errCloud (c : ℝ) (x : Space B f (r+1) N) := sqrt (normSq ((parts x).cloud-s.clipped c x))
def errCol (σ : Fin q → Fin B → Bool) (x : Space B f (r+1) N) := |dot (s.deltaCol x) (signVec (σ (s.row x)))|

theorem beta_distance (h : Fin H) (x : Space B f (r+1) N) :
    beta s.T s.R (1/64) h x=squaredDistance x (origin s.T h)+gammaSq B s.R (1/64) := by
  conv_rhs => rw [← assemble x,origin_blocks (f:=f) (d:=r+1),blocks_square]
  simp only [squaredDistance_eq_normSq_sub,sub_zero,beta]

theorem level_bounds (hB : (B:ℝ)≤s.R^2) :
    2*s.R^2 ≤ level B s.R (1/64) s.δ ∧ level B s.R (1/64) s.δ ≤ 4*s.R^2 := by
  have hh := gamma_bounds s.hR hB
  have hR := s.hR
  have hδ := s.hδ'
  have he := mul_nonneg s.hδ (sub_nonneg.mpr hδ)
  dsimp only [level,gammaSq] at *
  constructor <;> nlinarith only [hh.1,hR,hB,hδ,he,sq_nonneg s.δ,sq_nonneg s.R,
    mul_nonneg (show 0≤s.R by linarith) (show 0≤s.R-4 by linarith)]

theorem near_beta (hB : (B:ℝ)≤s.R^2) (h : Fin H) (x : Space B f (r+1) N) (hx : x∈s.good h)
    (hr : s.rho x ≤ 3) :
    s.R^2 ≤ beta s.T s.R (1/64) h x ∧ beta s.T s.R (1/64) h x ≤ 8*s.R^2 := by
  rw [beta_distance]
  have hR := s.hR
  have hΓ := gamma_bounds hR hB
  have he := euclideanDistance_triangle x (anchor s.T s.R h (s.col x)) (origin s.T h)
  rw [s.good_anchor h x hx,euclideanDistance_comm (anchor s.T s.R h (s.col x)),CoarseInput.anchor_radius _ _ (by linarith)] at he
  have he' := pow_le_pow_left₀ (euclideanDistance_nonneg _ _) (show euclideanDistance x (origin s.T h)≤2*s.R by linarith) 2
  rw [euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _)] at he'
  exact ⟨by linarith [squaredDistance_nonneg x (origin s.T h)],by nlinarith only [he',hΓ.2,sq_nonneg s.R]⟩

theorem retained_column (hB : (B:ℝ)≤s.R^2) (h : Fin H) (x : Space B f (r+1) N) (hx : x∈s.retained h) :
    colSize (parts x).col ≤ 4*s.R := by
  have hR := s.hR
  obtain ⟨hx',hc⟩ := mem_filter.mp hx
  by_cases he : z=2
  · have ht := hc.resolve_left (not_not.mpr he)
    have ha := col_size_add (s.deltaCol x) (spike (s.col x) s.R)
    have hh : s.deltaCol x+spike (s.col x) s.R=(parts x).col := by unfold deltaCol; abel
    have hsp : colSize (spike (s.col x) s.R)=s.R := by simp [colSize,spike,apply_ite abs,abs_of_pos (by linarith : 0<s.R)]
    rw [hh,hsp] at ha; linarith
  · exact good_column_size s.T s.R (by linarith) hB h (s.col x) x
      ((s.good_anchor h x hx').le.trans ((mem_filter.mp hx').2.resolve_left he))

theorem retained_admissible (hB : (B:ℝ)≤s.R^2) (h : Fin H) (c : ℝ) (hc : 0≤c) (x : Space B f (r+1) N)
    (hx : x ∈ s.retained h) : CellAdmissible r s.R c (s.radius h x) (s.clipped c x) := by
  have hx' := (mem_filter.mp hx).1
  have hR := s.hR
  unfold radius
  split_ifs with he
  · have ht := s.level_bounds hB
    exact ⟨by linarith [sq_nonneg s.R],by linarith [sq_nonneg s.R],s.clipped_size hc x⟩
  · exact ⟨(s.near_beta hB h x hx' ((mem_filter.mp hx').2.resolve_left he)).1,
      (s.near_beta hB h x hx' ((mem_filter.mp hx').2.resolve_left he)).2,s.clipped_size hc x⟩

private theorem raw_score_bound (hB : (B:ℝ)≤s.R^2) (h : Fin H) (x : Space B f (r+1) N)
    (hx : x∈s.good h) (hd : s.rho x ≤3) (σ : Fin q → Fin B → Bool) (v : Fin q → Euclidean (r+1))
    (hv : ∀ i, normSq (v i)=1) :
    maxScore (fun i => affine s.R (1/64) (parts x).col (parts x).row (parts x).cloud (s.rows i) (σ i) (v i)) ≤ 16*s.R := by
  have hR := s.hR
  have hr : 0≤s.R := by linarith
  have ha := (s.good_anchor h x hx).le.trans hd
  have hh := good_parts s.T s.R h (s.col x) x ha
  have hcol := good_column_size s.T s.R hr hB h (s.col x) x ha
  apply maxScore_le _ (by positivity); intro i
  have h₁ := (abs_le.mp ((signed_col_size (parts x).col (σ i)).trans hcol)).2
  have h₂ : |dot (parts x).row (s.rows i)| ≤ 3 := by
    simpa using measurement_dot_bound (parts x).row (s.rows i) (by norm_num : (0:ℝ)≤3) zero_le_one
      (by norm_num; exact hh.2.1) (by simp [s.hrow])
  have h₃ : |dot (parts x).cloud (v i)| ≤ 3 := by
    simpa using measurement_dot_bound (parts x).cloud (v i) (by norm_num : (0:ℝ)≤3) zero_le_one
      (by norm_num; exact hh.2.2.1) (by simp [hv])
  dsimp [affine]; linarith only [h₁,mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 hr,
    mul_le_mul_of_nonneg_left (abs_le.mp h₃).2 hr,hr]

theorem retained_error (z : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z) (hB : (B:ℝ)≤s.R^2) (h : Fin H) (c : ℝ), 0≤c → c≤1/64 →
      ∀ (σ : Fin q → Fin B → Bool) (v : Fin q → Euclidean (r+1)), (∀ i, normSq (v i)=1) →
      ∀ x ∈ s.retained h, |s.raw h σ v x-s.measured c h σ v x| ≤ C*s.R^(z-2)*
        (2*s.R*(s.errRow x+s.errCloud c x)+(2/64)*s.errCol σ x) := by
  obtain ⟨K,hK,hgain⟩ := gain_lipschitz (z:=z)
  refine ⟨max 1 K,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro H B q f r N k _ _ _ s hB h c hc hc' σ v hv x hx
  have hR := s.hR
  have hr : 0<s.R := by linarith
  let A := maxScore (fun i => affine s.R (1/64) (parts x).col (parts x).row (parts x).cloud (s.rows i) (σ i) (v i))
  let Y := if σ (s.row x) (s.col x) then 2*s.R*max (dot (s.clipped c x) (v (s.row x))) 0 else 0
  let D := 2*s.R*(s.errRow x+s.errCloud c x)+(2/64)*s.errCol σ x
  have hD : 0≤D := by dsimp only [D,errRow,errCloud,errCol]; positivity
  have hA : |A-Y| ≤ D := by
    have h := replace_projections s.R (1/64) c hr.le (by norm_num) (by norm_num) hc hc' (parts x).col
      (parts x).row (parts x).cloud (s.clipped c x) (s.retained_column hB h x hx) (s.clipped_size hc x)
      s.rows s.hrow s.hsep σ v hv (s.row x) (s.col x)
    dsimp only at h
    rw [final_score s.R (1/64) c hr.le hc (by linarith) _ (s.hrow _) _ _ (s.clipped_size hc x) (hv _)] at h
    rw [show (2:ℝ)*(1/64)=2/64 by norm_num] at h
    exact h
  have hmeasure : s.measured c h σ v x=gain (z/2) (s.radius h x) Y :=
    (gain_final (α:=z/2) (R:=s.R) (β:=s.radius h x) _ _ _).symm
  rw [hmeasure]; change |gain (z/2) _ A-gain (z/2) _ Y| ≤ max 1 K*s.R^(z-2)*D
  by_cases he : z=2
  · simp only [he,show (2:ℝ)/2=1 by norm_num,sub_self,Real.rpow_zero,mul_one,gain,Real.rpow_one,sub_sub_cancel]
    exact hA.trans (le_mul_of_one_le_left hD (le_max_left _ _))
  · have hx' := (mem_filter.mp hx).1
    have ht := (mem_filter.mp hx').2.resolve_left he
    have hb := s.near_beta hB h x hx' ht
    have hA₀ : 0≤A := maxScore_zero_le _
    have hA' : A ≤ 16*s.R := s.raw_score_bound hB h x hx' ht σ v hv
    have hY₀ : 0≤Y := by dsimp only [Y]; split <;> positivity
    have hv' : |dot (s.clipped c x) (v (s.row x))|≤c := by
      simpa using measurement_dot_bound _ _ hc zero_le_one (s.clipped_size hc x) (by simp [hv])
    have hY : Y≤2*s.R := by
      dsimp only [Y]; split
      · apply mul_le_of_le_one_right (by positivity)
        exact max_le ((abs_le.mp hv').2.trans (by linarith)) (by norm_num)
      · positivity
    have hlarge := mul_nonneg hr.le (show 0≤s.R-32 by linarith)
    simp only [radius,if_neg he]
    apply (hgain s.R (beta s.T s.R (1/64) h x) A Y hr (by nlinarith only [hb.1,hA',hlarge])
      (by linarith [sq_nonneg s.R]) (by nlinarith only [hb.1,hY,hlarge,hr.le]) (by linarith [sq_nonneg s.R])).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)) hA
      (abs_nonneg _) (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.rpow_nonneg hr.le _))

theorem quadratic_large (s : Context H B q f r N k 2) (h : Fin H) (x : Space B f (r+1) N)
    (hc₀ : s.R/2 ≤ colSize (s.deltaCol x)) {c : ℝ} (hc : 0≤c) (hc' : c≤1/64)
    (σ : Fin q → Fin B → Bool) (v : Fin q → Euclidean (r+1)) (hv : ∀ i, normSq (v i)=1) :
    |s.raw h σ v x| ≤ 2*s.R*(s.errRow x+s.errCloud c x)+(6/64)*colSize (s.deltaCol x) := by
  have hR := s.hR
  have hr : 0≤s.R := by linarith
  let A := fun i => affine s.R (1/64) (parts x).col (parts x).row (parts x).cloud (s.rows i) (σ i) (v i)
  let D := fun i => affine s.R (1/64) (parts x).col (s.rows (s.row x)) (s.clipped c x) (s.rows i) (σ i) (v i)
  let S := 2*s.R*(s.errRow x+s.errCloud c x)
  have hS : 0≤S := by dsimp only [S,errRow,errCloud]; positivity
  have hd := maxScore_change A D hS (by
    intro i
    have h₁ := dot_unit_diff (parts x).row (s.rows (s.row x)) (s.rows i) (s.hrow i)
    have h₂ := dot_unit_diff (parts x).cloud (s.clipped c x) (v i) (hv i)
    dsimp only [A,D,affine,S,errRow,errCloud]
    apply abs_le.mpr
    constructor <;> linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 hr,
      mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 hr,mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 hr,
      mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 hr])
  have he := col_size_add (s.deltaCol x) (spike (s.col x) s.R)
  rw [show s.deltaCol x+spike (s.col x) s.R=(parts x).col by unfold deltaCol; abel,
    show colSize (spike (s.col x) s.R)=s.R by simp [colSize,spike,apply_ite abs,abs_of_nonneg hr]] at he
  have hD : maxScore D ≤ (6/64)*colSize (s.deltaCol x) := by
    apply maxScore_le _ (by linarith only [hc₀,hr]); intro i
    have h₁ := (le_abs_self _).trans (signed_col_size (parts x).col (σ i))
    have h₂ : |dot (s.rows (s.row x)) (s.rows i)| ≤ 1 := by
      simpa using measurement_dot_bound _ _ zero_le_one zero_le_one (by simp [s.hrow]) (by simp [s.hrow])
    have h₃ : |dot (s.clipped c x) (v i)|≤c := by
      simpa using measurement_dot_bound _ _ hc zero_le_one (s.clipped_size hc x) (by simp [hv])
    dsimp only [D,affine]
    linarith only [h₁,he,hc₀,mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 hr,
      mul_le_mul_of_nonneg_left ((abs_le.mp h₃).2.trans hc') hr]
  change |gain (2/2) _ (maxScore A)|≤S+_
  simp only [show (2:ℝ)/2=1 by norm_num,gain,Real.rpow_one,sub_sub_cancel,abs_of_nonneg (maxScore_zero_le A)]
  linarith only [(abs_le.mp hd).2,hD]

end CapacitatedCoresets.FineCloud.Context
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud.Context
open Real Finset
open CoarseInput (anchorQuery anchor origin reserveVector)

theorem radial_tail {z : ℝ} (hz : 1 ≤ z) (hne : z ≠ 2) :
    ∃ C : ℝ, 0<C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z),
      (∑ x ∈ s.Q.support.filter (fun x => 3<s.rho x), s.Q.weight x*(1+s.rho x^z)) ≤ C*s.ε*s.P.mass := by
  classical
  obtain ⟨K,hK,hbound⟩ := coreset_anchor_radial hz hne
  refine ⟨2^z*K,by positivity,?_⟩
  intro H B q f r N k _ _ _ s
  let b := sqrt (1+s.δ^2)
  let A := anchorQuery (H:=H) (B:=B) (q:=Inner f (r+1)) (N:=N) s.T s.R
  let W := s.Q.support.filter (fun x => 3<s.rho x)
  have hδ := s.hδ
  have hδ' := s.hδ'
  have hb : 0<b := by dsimp only [b]; positivity
  have hb' : b≤3/2 := by
    apply Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ'),hδ']
  have hk : Fintype.card (Fin H × Fin B) ≤ k := by simp; have hh := s.hk; omega
  have hP (x) (hx : x ∈ s.P.support) : nearestDistance A x=b ∧ dot x (reserveVector s.res)=0 := by
    have hm := WeightedPointSet.weighted_family_support (point (H:=H) (B:=B) (N:=N) s.T s.R s.δ s.rows)
      (fun a : Labels H q B r => s.w a.2.2.2.1/2) (fun a => div_nonneg (s.hw _) (by norm_num)) hx
    obtain ⟨a,rfl⟩ := (WeightedPointSet.mem_indexedSites _ _).mp hm
    refine ⟨shell _ _ _ _ s.hrow a,?_⟩
    have he := s.input_orth a.1 a
    rw [dot_comm,dot_sub_right,dot_comm _ (origin s.T a.1),CoarseInput.reserve_origin,sub_zero,dot_comm] at he
    exact he
  have hA (i) : dot (A i) (reserveVector s.res)=0 := by
    dsimp only [A,anchorQuery,anchor,reserveVector]
    rw [dot_toCoordinates]; simp [CoarseInput.coords,dot,Fintype.sum_sum_type]
  have hh := (hbound s.P s.Q A (reserveVector s.res) b s.ε hb (CoarseInput.reserve_unit _ s.hres) hk
    s.hcore hP s.horth hA ∅ W (empty_subset _) (filter_subset _ _) (by simp)
    (fun x hx => Or.inr ((le_div_iff₀ hb).mpr (by
      have he := (mem_filter.mp hx).2
      change 3<s.rho x at he
      change 2*b≤s.rho x; linarith)))).2
  have hz₀ : 0≤z := by linarith
  have h₂ : 1≤(2:ℝ)^z := Real.one_le_rpow (by norm_num) hz₀
  calc
    _ ≤ ∑ x ∈ W, 2^z*(s.Q.weight x*(1+(nearestDistance A x/b)^z)) := by
      apply sum_le_sum; intro x hx
      have hr := nearestDistance_nonneg A x
      have ht := div_nonneg hr hb.le
      have he : nearestDistance A x ≤ 2*(nearestDistance A x/b) := by
        calc
          _ = b*(nearestDistance A x/b) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ht
      have hp := Real.rpow_le_rpow hr he hz₀
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht] at hp
      change s.Q.weight x*(1+(nearestDistance A x)^z) ≤ _
      calc
        _ ≤ s.Q.weight x*(2^z*(1+(nearestDistance A x/b)^z)) := by
          apply mul_le_mul_of_nonneg_left _ (s.Q.nonneg x)
          linarith only [hp,h₂]
        _ = _ := by ring
    _ = 2^z*(∑ x ∈ W, s.Q.weight x*(1+(nearestDistance A x/b)^z)) := by rw [mul_sum]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0≤(2:ℝ)^z)]

end CapacitatedCoresets.FineCloud.Context
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud.Context
open Real Finset
variable {H B q f r N k : ℕ} {z : ℝ} [NeZero H] [NeZero B] [NeZero q]
variable (s : Context H B q f r N k z)

def penalty (x : Space B f (r+1) N) :=
  if z=2 then colSize (s.deltaCol x) else if 3<s.rho x then s.R^z*(1+s.rho x^z) else 0

theorem penalty_nonneg (x : Space B f (r+1) N) : 0≤s.penalty x := by
  have hR : 0≤s.R := by linarith [s.hR]
  have hh : 0≤s.rho x := nearestDistance_nonneg _ _
  unfold penalty; split_ifs
  · exact sum_nonneg (fun _ _ => abs_nonneg _)
  · positivity
  · rfl

theorem total_penalty (z : ℝ) (hz : 1≤z) :
    ∃ D : ℝ, 0<D ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z), (B:ℝ)≤s.R^2 →
      (∑ x ∈ s.Q.support, s.Q.weight x*s.penalty x) ≤ H*(D*s.ε*s.P.mass) := by
  by_cases he : z=2
  · subst z
    refine ⟨3,by norm_num,?_⟩
    intro H B q f r N k _ _ _ s hB
    simp only [penalty,if_true]
    have hH := s.hH
    rw [Real.rpow_two] at hH
    exact (global_columns s).trans (mul_le_mul_of_nonneg_right (hB.trans hH)
      (mul_nonneg (mul_nonneg (by norm_num) s.hε.le) s.P.mass_nonneg))
  · obtain ⟨D,hD,hh⟩ := radial_tail hz he
    refine ⟨D,hD,?_⟩
    intro H B q f r N k _ _ _ s _
    have hR : 0≤s.R := by linarith [s.hR]
    have hb := hh s
    have h₁ := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hR z)
    have h₂ := mul_le_mul_of_nonneg_right s.hH (mul_nonneg (mul_nonneg hD.le s.hε.le) s.P.mass_nonneg)
    apply le_trans _ (h₁.trans h₂)
    simp only [penalty,if_neg he,mul_ite,mul_zero,sum_filter,mul_sum]
    apply sum_le_sum; intro x hx
    split_ifs <;> ring_nf <;> rfl

theorem sparse_copy (z : ℝ) (hz : 1≤z) :
    ∃ D : ℝ, 0<D ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z) (M : ℝ), (B:ℝ)≤s.R^2 → 0<M → 0<s.P.mass →
      (s.Q.supportSize:ℝ) ≤ H*M/32 →
      ∃ h : Fin H, ((s.near h).card:ℝ) ≤ M/4 ∧
        (∑ x ∈ s.near h, s.Q.weight x*s.penalty x) ≤ D*s.ε*s.P.mass := by
  obtain ⟨D,hD,hbudget⟩ := total_penalty z hz
  refine ⟨4*D,by positivity,?_⟩
  intro H B q f r N k _ _ _ s M hB hM hn hs
  have hε := s.hε
  obtain ⟨h,hc,_,hp⟩ := CoarseInput.choose_copy s.Q.support
    (fun x => (CoarseInput.owner (H:=H) s.T s.R x).1) (fun _ => 0)
    (fun x => s.Q.weight x*s.penalty x) (fun _ => le_rfl) (fun x => mul_nonneg (s.Q.nonneg x) (s.penalty_nonneg x))
    (M:=M/2) (E:=1) (D:=D*s.ε*s.P.mass) (by positivity) zero_lt_one (by positivity)
    (by change (s.Q.supportSize:ℝ)≤_; linarith only [hs]) (by simp) (hbudget s hB)
  refine ⟨h,?_,?_⟩
  · change ((s.near h).card:ℝ) ≤ _ at hc
    linarith only [hc]
  · change (∑ x ∈ s.near h, _) ≤ _ at hp
    linarith only [hp]

end CapacitatedCoresets.FineCloud.Context
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud.Context
open Real Finset
open CoarseInput (origin)

variable {H B q f r N k : ℕ} {z : ℝ} [NeZero H] [NeZero B] [NeZero q]
variable (s : Context H B q f r N k z)

def movement (c : ℝ) (σ : Fin q → Fin B → Bool) (x : Space B f (r+1) N) :=
  2*s.R*(s.errRow x+s.errCloud c x)+(2/64)*s.errCol σ x

theorem movement_nonneg (c : ℝ) (σ : Fin q → Fin B → Bool) (x : Space B f (r+1) N) :
    0≤s.movement c σ x := by
  have hR : 0≤s.R := by linarith [s.hR]
  dsimp only [movement,errRow,errCloud,errCol]; positivity

theorem site_error (z : ℝ) (hz : 1≤z) :
    ∃ K L : ℝ, 0<K ∧ 0<L ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q f r N k z) (h : Fin H), (B:ℝ)≤s.R^2 →
      ∀ c : ℝ, 0≤c → c≤1/64 → ∀ (σ : Fin q → Fin B → Bool) (v : Fin q → Euclidean (r+1)),
      (∀ i, normSq (v i)=1) → ∀ x ∈ s.near h,
      |s.raw h σ v x-(if x∈s.retained h then s.measured c h σ v x else 0)| ≤
        (if x∈s.good h then K*s.R^(z-2)*s.movement c σ x else 0)+L*s.penalty x := by
  classical
  obtain ⟨K,hK,hkeep⟩ := retained_error z
  refine ⟨max K 1,4^z+1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),by positivity,?_⟩
  intro H B q f r N k _ _ _ s h hB c hc hc' σ v hv x hx
  have hR := s.hR
  have hr : 0<s.R := by linarith
  have hp := s.penalty_nonneg x
  have hm := s.movement_nonneg c σ x
  have hL : (0:ℝ)≤4^z+1 := by positivity
  by_cases ht : x∈s.retained h
  · have hg := (mem_filter.mp ht).1
    rw [if_pos ht,if_pos hg]
    apply (hkeep s hB h c hc hc' σ v hv x ht).trans
    apply le_add_of_le_of_nonneg _ (mul_nonneg hL hp)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)) hm
  rw [if_neg ht,sub_zero]
  by_cases hg : x∈s.good h
  · have he : z=2 ∧ s.R/2≤colSize (s.deltaCol x) := by
      simpa only [retained,mem_filter,hg,true_and,not_or,not_not,not_lt] using ht
    obtain ⟨rfl,he'⟩ := he
    rw [if_pos hg,sub_self,Real.rpow_zero,mul_one,penalty,if_pos rfl]
    apply (quadratic_large s h x he' hc hc' σ v hv).trans
    have hl : (6/64)*colSize (s.deltaCol x) ≤ ((4:ℝ)^(2:ℝ)+1)*colSize (s.deltaCol x) := by
      apply mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg (fun _ _ => abs_nonneg _))
    have hs := le_mul_of_one_le_left hm (le_max_right K 1)
    dsimp only [movement] at hs ⊢
    linarith only [hs,hl,show 0≤s.errCol σ x from abs_nonneg _]
  · have he : z≠2 ∧ 3<s.rho x := by simpa only [good,mem_filter,hx,true_and,not_or,not_le] using hg
    rw [if_neg hg,zero_add,penalty,if_neg he.1,if_pos he.2]
    obtain ⟨hC,hD⟩ := query_radii s.T s.R h s.hR hB s.res s.hres s.rows s.hrow σ v hv
    have hown := (mem_filter.mp hx).2
    have hh := CoarseInput.owned_bad_bound s.T s.R z (by linarith) (by linarith) h _ _ hC hD x hown
    rw [representative_response s.T s.R (1/64) z h s.rows s.hrow s.res s.hres ((sq_nonneg s.R).trans (gamma_bounds s.hR hB).1)
      σ v hv x (s.horth x (mem_filter.mp hx).1)] at hh
    change |s.raw h σ v x| ≤ 4^z*s.R^z*(1+s.rho x^z) at hh
    have hp' : 0≤s.R^z*(1+s.rho x^z) := mul_nonneg (Real.rpow_nonneg hr.le _) (by
      exact add_nonneg zero_le_one (Real.rpow_nonneg (show 0≤s.rho x from nearestDistance_nonneg _ _) z))
    linarith only [hh,hp']

theorem cloud_sum (c : ℝ) (h : Fin H) :
    (∑ x ∈ s.good h, s.Q.weight x*s.errCloud c x)=
      ∑ x ∈ (s.good h).filter (fun x => c<sqrt (normSq (parts x).cloud)), s.Q.weight x*sqrt (normSq (parts x).cloud) := by
  rw [sum_filter]; apply sum_congr rfl; intro x hx
  dsimp only [errCloud,clipped]
  split_ifs <;> simp [normSq,dot]

theorem weighted_movement (z : ℝ) (hz : 1≤z) :
    ∃ C : ℝ, 0<C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q (f+1) r N k z) (h : Fin H) (σ : Fin q → Fin B → Bool) (c : ℝ),
      2≤H → (B:ℝ)≤s.R^2 → 0≤c → s.δ≤c/(100*(r+1:ℕ)) →
      s.R^(z-2)*(∑ x ∈ s.good h, s.Q.weight x*s.movement c σ x) ≤
        C*(1+sqrt (f+1:ℕ)+sqrt (r+1:ℕ))*s.ε*s.P.mass := by
  obtain ⟨U,hU,hrow⟩ := row_movement z hz
  obtain ⟨V,hV,hcloud⟩ := cloud_movement z hz
  obtain ⟨W,hW,hcol⟩ := signed_column_error z hz
  let C := 32*sqrt 3*(U+V)+W
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro H B q f r N k _ _ _ s h σ c hH hB hc hδ
  have hR : 0<s.R := by linarith [s.hR]
  let g := s.R^(z-2)
  let J := s.ε*s.P.mass
  have hg : 0<g := by dsimp [g]; positivity
  have hJ : 0≤J := mul_nonneg s.hε.le s.P.mass_nonneg
  let rowSum := ∑ x ∈ s.good h, s.Q.weight x*s.errRow x
  let cloudSum := ∑ x ∈ s.good h, s.Q.weight x*s.errCloud c x
  let colSum := ∑ x ∈ s.good h, s.Q.weight x*s.errCol σ x
  have ha : rowSum*(s.R/8*g) ≤ 2*sqrt 3*sqrt (f+1:ℕ)*U*J := by
    apply (le_div_iff₀ (by positivity)).mp
    exact (hrow s h).trans_eq (by dsimp only [J,g]; ring)
  have hb : cloudSum*(s.R/8*g) ≤ 2*sqrt 3*sqrt (r+1:ℕ)*V*J := by
    apply (le_div_iff₀ (by positivity)).mp
    dsimp only [cloudSum]; rw [cloud_sum]
    exact (hcloud s h c hc hδ).trans_eq (by dsimp only [J,g]; ring)
  have hw := (le_div_iff₀ hg).mp (hcol s h σ hH hB)
  change colSum*g ≤ W*s.ε*s.P.mass at hw
  have he : (∑ x ∈ s.good h, s.Q.weight x*s.movement c σ x)=2*s.R*(rowSum+cloudSum)+(2/64)*colSum := by
    dsimp only [movement,rowSum,cloudSum,colSum]
    simp only [mul_add,mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro x hx; ring
  rw [he]
  let F := sqrt (f+1:ℕ)
  let D := sqrt (r+1:ℕ)
  have ha' : 32*sqrt 3*U*F*J ≤ C*F*J := by
    apply mul_le_mul_of_nonneg_right _ hJ
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    dsimp only [C]; nlinarith only [mul_nonneg (sqrt_nonneg 3) hV.le,hW.le]
  have hb' : 32*sqrt 3*V*D*J ≤ C*D*J := by
    apply mul_le_mul_of_nonneg_right _ hJ
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    dsimp only [C]; nlinarith only [mul_nonneg (sqrt_nonneg 3) hU.le,hW.le]
  have hw' : (2/64)*W*J ≤ C*J := by
    apply mul_le_mul_of_nonneg_right _ hJ
    dsimp only [C]; nlinarith only [mul_nonneg (sqrt_nonneg 3) (add_nonneg hU.le hV.le),hW.le]
  change g*_ ≤ C*(1+F+D)*s.ε*s.P.mass
  change rowSum*(s.R/8*g) ≤ 2*sqrt 3*F*U*J at ha
  change cloudSum*(s.R/8*g) ≤ 2*sqrt 3*D*V*J at hb
  rw [mul_assoc W] at hw
  change colSum*g ≤ W*J at hw
  rw [mul_assoc (C*(1+F+D))]
  change _ ≤ C*(1+F+D)*J
  linarith only [ha,hb,hw,ha',hb',hw']

theorem localized_sparse (z : ℝ) (hz : 1≤z) :
    ∃ C : ℝ, 0<C ∧ ∀ {H B q f r N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (s : Context H B q (f+1) r N k z) (c M : ℝ) (w : PatternIndex r → ℚ),
      (∀ a, s.w a=(w a:ℝ)) → 2≤H → (B:ℝ)≤s.R^2 → 0≤c → c≤1/64 → s.δ≤c/(100*(r+1:ℕ)) →
      0<M → 0<s.P.mass → (s.Q.supportSize:ℝ) ≤ H*M/32 →
      ∃ h : Fin H, ((s.retained h).card:ℝ) ≤ M/4 ∧
      ∀ (σ : Fin q → Fin B → Bool) (v : Fin q → Euclidean (r+1)), (∀ i, normSq (v i)=1) →
      |(∑ x ∈ s.retained h, s.Q.weight x*s.measured c h σ v x)-
        ∑ i, ∑ j : Fin B, if σ i j then cellTarget r (z/2) s.R s.δ (level B s.R (1/64) s.δ) w (v i) else 0| ≤
        C*(1+sqrt (f+1:ℕ)+sqrt (r+1:ℕ))*s.ε*s.P.mass := by
  classical
  obtain ⟨K,L,hK,hL,hsite⟩ := site_error z hz
  obtain ⟨C,hC,hmove⟩ := weighted_movement z hz
  obtain ⟨D,hD,hcopy⟩ := sparse_copy z hz
  let A := 2*(2^z+4^z)+5*z*2^(z-1)*2^z
  have hz' : 0<z := by linarith
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A+K*C+L*D,by positivity,?_⟩
  intro H B q f r N k _ _ _ s c M w hw hH hB hc hc' hδ hM hn hs
  obtain ⟨h,ht,hp⟩ := hcopy s M hB hM hn hs
  refine ⟨h,(by exact_mod_cast card_le_card ((filter_subset _ _).trans (filter_subset _ _)) :
    ((s.retained h).card:ℝ) ≤ (s.near h).card).trans ht,?_⟩
  intro σ v hv
  let t := s.near h
  let g := s.good h
  let u := s.retained h
  let F := fun x => s.raw h σ v x
  let G := fun x => if x ∈ u then s.measured c h σ v x else 0
  let Δ := fun x => if x∈g then K*s.R^(z-2)*s.movement c σ x else 0
  have hus : u⊆t := (filter_subset _ _).trans (filter_subset _ _)
  have hgs : g⊆t := filter_subset _ _
  have hm : (∑ x ∈ t, s.Q.weight x*G x) = ∑ x ∈ u, s.Q.weight x*s.measured c h σ v x := by
    simp only [G,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hus]
  have hd : (∑ x ∈ t, s.Q.weight x*Δ x)=K*s.R^(z-2)*∑ x ∈ g, s.Q.weight x*s.movement c σ x := by
    simp only [Δ,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hgs,mul_sum]
    apply sum_congr rfl; intro x hx; ring
  have hwgt : |(∑ x ∈ t, s.Q.weight x*F x)-(∑ x ∈ u, s.Q.weight x*s.measured c h σ v x)| ≤
      K*s.R^(z-2)*(∑ x ∈ g, s.Q.weight x*s.movement c σ x)+L*(∑ x ∈ t, s.Q.weight x*s.penalty x) := by
    rw [← hm,← sum_sub_distrib,← hd,mul_sum,← sum_add_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum; intro x hx
    rw [← mul_sub,abs_mul,abs_of_nonneg (s.Q.nonneg x)]
    have h₁ := mul_le_mul_of_nonneg_left (hsite s h hB c hc hc' σ v hv x hx) (s.Q.nonneg x)
    change _ ≤ s.Q.weight x*(Δ x+L*s.penalty x) at h₁
    linarith only [h₁]
  let P := 1+sqrt (f+1:ℕ)+sqrt (r+1:ℕ)
  have hP : 1≤P := by dsimp [P]; linarith [sqrt_nonneg (f+1:ℕ),sqrt_nonneg (r+1:ℕ)]
  have h₁ := mul_le_mul_of_nonneg_left (hmove s h σ c hH hB hc hδ) hK.le
  have h₂ := mul_le_mul_of_nonneg_left hp hL.le
  have hb := raw_measurement s hz hB w hw h σ v hv
  let X := ∑ x ∈ t, s.Q.weight x*F x
  let Y := ∑ x ∈ u, s.Q.weight x*s.measured c h σ v x
  let Z := ∑ i, ∑ j : Fin B, if σ i j then cellTarget r (z/2) s.R s.δ (level B s.R (1/64) s.δ) w (v i) else 0
  change |X-Z| ≤ A*s.ε*s.P.mass at hb
  change |X-Y| ≤ _ at hwgt
  change _ ≤ K*(C*P*s.ε*s.P.mass) at h₁
  change |Y-Z| ≤ (A+K*C+L*D)*P*s.ε*s.P.mass
  rw [abs_sub_comm X Y] at hwgt
  have hscale := mul_le_mul_of_nonneg_right hP (show 0≤(A+L*D)*s.ε*s.P.mass from
    mul_nonneg (mul_nonneg (add_nonneg hA.le (mul_nonneg hL.le hD.le)) s.hε.le) hn.le)
  linarith only [abs_sub_le Y X Z,hwgt,hb,h₁,h₂,hscale]

end CapacitatedCoresets.FineCloud.Context
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset

private theorem normalize_coreset {H B q f r N k : ℕ} (T R δ z ε : ℝ) (hz : 0≤z)
    (rows : Fin q → Euclidean f) (w : PatternIndex r → ℝ) (hw : ∀ i, 0≤w i)
    (μ : ℝ) (hμ : 0<μ) (m : PatternIndex r → ℕ) (hm : ∀ a, (m a:ℝ)=μ*w a/2)
    (Q : WeightedPointSet (Space B f (r+1) N)) (hc : IsUnconstrainedCoreset (input (H:=H) T R δ rows m) Q k z ε) :
    IsUnconstrainedCoreset (law (H:=H) T R δ rows w hw) (WeightedPointSet.rescale μ⁻¹ (inv_pos.mpr hμ).le Q) k z ε := by
  intro j hj hjk C
  haveI : Nonempty (Fin j) := Fin.pos_iff_nonempty.mp hj
  have hh := hc j hj hjk C
  simp only [unconstrainedCost_eq_nearest _ _ hz] at hh ⊢
  rw [WeightedPointSet.rescale_sum _ (inv_pos.mpr hμ)]
  have he (g : Space B f (r+1) N → ℝ) :
      (input (H:=H) T R δ rows m).sum g=μ*(law (H:=H) T R δ rows w hw).sum g := by
    rw [input,law,WeightedPointSet.weighted_family_sum,WeightedPointSet.weighted_family_sum,mul_sum]
    apply sum_congr rfl; intro a _; rw [hm]; ring
  rw [he] at hh
  apply le_of_mul_le_mul_left (a:=μ) _ hμ
  rw [← abs_of_pos hμ,← abs_mul,abs_of_pos hμ,mul_sub,mul_inv_cancel_left₀ hμ.ne']
  linarith only [hh]

theorem grid_lower (z : ℝ) (hz : 1≤z) :
    ∃ C : ℝ, 0<C ∧ ∀ (H B q f r k m₀ : ℕ) [NeZero H] [NeZero B] [NeZero q]
      (R ε δ c η : ℝ) (rows : Fin q → Euclidean (f+1)) (w : PatternIndex r → ℚ),
      512≤R → (B:ℝ)≤R^2 → R^z ≤ H → 2≤H → 3*(H*B)+3*q+2≤k → 0<ε → ε≤1 →
      0≤δ → δ≤1/64 → 0≤c → c≤1/64 → δ≤c/(100*(r+1:ℕ)) →
      (∀ i, normSq (rows i)=1) → (∀ i l, i≠l → dot (rows i) (rows l)≤1/2) →
      (∀ a, 1<(w a:ℝ) ∧ (w a:ℝ)<2) →
      CellHardness r (z/2) R c (4*((H*q*B:ℕ):ℝ)*Fintype.card (PatternIndex r)) η m₀
        (cellTarget r (z/2) R δ (level B R (1/64) δ) w) →
      0<η → 0<m₀ → 8*C*(1+sqrt (f+1:ℕ)+sqrt (r+1:ℕ))*ε*H*Fintype.card (PatternIndex r) ≤ η →
      MultisetUnconstrainedHardInstance k z ε (((H*q*B*m₀:ℕ):ℝ)/32) := by
  classical
  obtain ⟨C,hC,hlocal⟩ := Context.localized_sparse z hz
  refine ⟨C,hC,?_⟩
  intro H B q f r k m₀ _ _ _ R ε δ c η rows w hR hB hH hH' hk hε hε' hδ hδ' hc hc' hδc hrow hsep hw hhard hη hm₀ hprec
  let n := H*q*B*m₀
  let N := n+1
  let T := 100*R/ε
  let W := fun a => (w a:ℝ)
  have hW (a) : 0≤W a := le_trans zero_le_one (hw a).1.le
  obtain ⟨μ,hμ,m,hm⟩ := realize_weights w (fun a => by have ha : 0≤(w a:ℝ) := hW a; exact_mod_cast ha)
  have hμ' : 0<(μ:ℝ) := by exact_mod_cast hμ
  let P := input (H:=H) (B:=B) (N:=N) T R δ rows m
  refine ⟨_,P,integral _ _ _ _ _,?_⟩
  intro Q hcore
  by_contra! hs
  let S := WeightedPointSet.rescale (μ:ℝ)⁻¹ (inv_pos.mpr hμ').le Q
  have he : S.supportSize=Q.supportSize := congrArg card (WeightedPointSet.rescale_support _ (inv_pos.mpr hμ') Q)
  have hsN : S.supportSize<N := by
    rw [he]; dsimp only [N]
    have ht : (Q.supportSize:ℝ)≤n := by change (Q.supportSize:ℝ)<(n:ℝ)/32 at hs; linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact Nat.lt_succ_of_le (by exact_mod_cast ht)
  obtain ⟨u,hu,hSu⟩ := CoarseInput.reserve_block S hsN
  let s : Context H B q (f+1) r N k z :=
    ⟨R,δ,ε,hR,hδ,hδ',hε,hε',hH,hk,rows,hrow,hsep,W,hW,S,u,hu,hSu,
      normalize_coreset T R δ z ε (by linarith) rows W hW μ hμ' m hm Q hcore⟩
  let Np : ℝ := Fintype.card (PatternIndex r)
  let J : ℝ := (H*q*B:ℕ)
  let M : ℝ := (q:ℝ)*B*m₀
  have hq : 0<(q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hB' : 0<(B:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  have hH₀ : 0<(H:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H)
  have hJ : 0<J := by dsimp only [J]; push_cast; positivity
  have hM : 0<M := by dsimp only [M]; positivity
  have hN : (n:ℝ)=(H:ℝ)*M := by dsimp only [n,M]; push_cast; ring
  have hj : J=(H:ℝ)*q*B := by dsimp only [J]; push_cast; ring
  have hmass : s.P.mass=J*∑ a, W a := by
    dsimp only [Context.P]; rw [law_mass,copyMass,hj]; change (H:ℝ)*((q:ℝ)*B*∑ a, W a)=_; ring
  have hmass' : 0<s.P.mass := by
    rw [hmass]; exact mul_pos hJ (sum_pos (fun a _ => zero_lt_one.trans (hw a).1) univ_nonempty)
  have hmass₂ : s.P.mass ≤ 2*J*Np := by
    rw [hmass]
    have h := sum_le_sum (s:=univ) (fun a _ => (hw a).2.le)
    simp only [sum_const,card_univ,nsmul_eq_mul] at h
    have hp := mul_le_mul_of_nonneg_left h hJ.le
    dsimp only [W,Np]; linarith only [hp]
  have hs' : (s.Q.supportSize:ℝ) ≤ H*M/32 := by
    change (S.supportSize:ℝ) ≤ _
    rw [he,← hN]; exact hs.le
  obtain ⟨h,hcount,ht⟩ := hlocal s c M w (fun _ => rfl) hH' hB hc hc' hδc hM hmass' hs'
  have hmassQ := (abs_le.mp (unconstrained_mass_error s.P s.Q (CoarseInput.reserveVector s.res)
    (CoarseInput.reserve_unit _ s.hres) (by omega) (by linarith) s.hcore)).2
  have hmQ : (∑ x ∈ s.retained h, s.Q.weight x) ≤ 4*J*Np := by
    have hsupp : s.retained h ⊆ s.Q.support := fun x hx => s.good_support h x (mem_filter.mp hx).1
    have h₁ := sum_le_sum_of_subset_of_nonneg (f:=fun x => s.Q.weight x) hsupp (fun x _ _ => s.Q.nonneg x)
    change _ ≤ _ at h₁
    have h₂ : (∑ x ∈ s.Q.support, s.Q.weight x)=s.Q.mass := by simp [WeightedPointSet.mass,WeightedPointSet.sum]
    rw [h₂] at h₁
    change s.Q.mass-s.P.mass ≤ ε*s.P.mass at hmassQ
    linarith only [h₁,hmassQ,hmass₂,mul_le_mul_of_nonneg_right hε' hmass'.le]
  let L := 1+sqrt (f+1:ℕ)+sqrt (r+1:ℕ)
  have hE : 2*(C*L*s.ε*s.P.mass) ≤ (Fintype.card (Fin q × Fin B):ℝ)*η/2 := by
    change 8*C*L*ε*H*Np≤η at hprec
    have h₁ := mul_le_mul_of_nonneg_left hprec (mul_nonneg hq.le hB'.le)
    have h₂ := mul_le_mul_of_nonneg_left hmass₂ (show 0≤C*L*ε by dsimp only [L]; positivity)
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]; change 2*(C*L*ε*s.P.mass)≤_
    rw [hj] at h₂; linarith only [h₁,h₂]
  have hfin := count_retained s.Q (s.retained h) (fun x => (s.row x,s.col x))
    (s.radius h) (s.clipped c) _ (cellTarget_even _ _ _ _ _ _) hhard hmQ (s.retained_admissible hB h c hc)
    hη hE (fun σ v hv => ht σ v hv)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hfin
  change M/2 ≤ _ at hfin
  linarith only [hfin,hcount,hM]

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Real

theorem grid_log_exp {k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (he : 0<ε) : 1/ε ≤ exp (logScale k ε) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ)/ε := by positivity
  calc
    _ ≤ (k:ℝ)/ε := div_le_div_of_nonneg_right hk' he.le
    _ = exp (log ((k:ℝ)/ε)) := (exp_log hp).symm
    _ ≤ _ := exp_le_exp.mpr (by dsimp [logScale]; linarith)

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset

theorem fine_grid_counts {z R : ℝ} (hz : 1≤z) (hR : 512≤R) (k : ℕ) (hk : 64≤k)
    (hscale : R^(z+2)=(k:ℝ)/4096) :
    let H := ⌈R^z⌉₊
    let B := ⌊R^2⌋₊
    let q := k/32
    2≤H ∧ 0<B ∧ 0<q ∧ (B:ℝ)≤R^2 ∧ R^z≤H ∧ (H:ℝ)≤2*R^z ∧ 3*(H*B)+3*q+2≤k ∧
      (k:ℝ)^2 ≤ 524288*((H*q*B:ℕ):ℝ) ∧ ((H*q*B:ℕ):ℝ)≤(k:ℝ)^2 := by
  intro H B q
  have hr : 0<R := by linarith
  have hRz : R≤R^z := by simpa using Real.rpow_le_rpow_of_exponent_le (show 1≤R by linarith) hz
  have hH : R^z≤H := Nat.le_ceil _
  have hH' : (H:ℝ)≤2*R^z := by have a := Nat.ceil_lt_add_one (Real.rpow_nonneg hr.le z); change (⌈R^z⌉₊:ℝ)≤_; linarith
  have hB := Nat.floor_le (sq_nonneg R)
  have hB' : R^2/2≤(B:ℝ) := by
    have a := Nat.lt_floor_add_one (R^2); change _≤(⌊R^2⌋₊:ℝ); nlinarith only [a,sq_nonneg (R-2),hR]
  have hcap := (coarse_grid_counts hz (by linarith : 4≤R) k (by omega)
    (by rw [hscale]; linarith [Nat.cast_nonneg (α:=ℝ) k])).1
  change 16*(H*B)≤k at hcap
  have hq : k≤64*q := by dsimp [q]; omega
  have hq' : (k:ℝ)≤64*(q:ℝ) := by exact_mod_cast hq
  have hJ : (k:ℝ)^2≤524288*((H*q*B:ℕ):ℝ) := by
    rw [Real.rpow_add hr,Real.rpow_two] at hscale
    have hp := mul_le_mul hH hB' (by positivity) (Nat.cast_nonneg _)
    have hc : (k:ℝ)≤8192*((H:ℝ)*B) := by linarith only [hp,hscale]
    have hh := mul_le_mul hq' hc (Nat.cast_nonneg _) (by positivity)
    push_cast; linarith only [hh]
  have hJ' : H*q*B≤k^2 := by
    rw [show H*q*B=(H*B)*q by ring,pow_two]
    exact Nat.mul_le_mul (by omega) (by dsimp [q]; omega)
  refine ⟨by exact_mod_cast (show (2:ℝ)≤H by linarith),?_,by dsimp [q]; omega,hB,hH,hH',by dsimp [q]; omega,hJ,by exact_mod_cast hJ'⟩
  exact_mod_cast (show (0:ℝ)<B by nlinarith only [hB',sq_nonneg (R-1),hR])

theorem dimension_factor {F d U L : ℝ} (hF : 0≤F) (hd : 0≤d) (hU : 0≤U) (hL : 1≤L)
    (hf' : F≤U*L) (hd' : d≤U*L) : 1+sqrt F+sqrt d ≤ (1+2*sqrt U)*sqrt L := by
  have ha := sqrt_le_sqrt hf'
  have hb := sqrt_le_sqrt hd'
  rw [sqrt_mul hU] at ha hb
  have hl : 1≤sqrt L := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  linarith only [ha,hb,hl]

theorem log_bound {C γ U : ℝ} (hC : 2≤C) (hγ : 0<γ) (hγ' : γ≤1) (hU : 0<U) :
    ∃ K : ℝ, 0<K ∧ ∀ {J k r : ℕ} {L : ℝ}, 1≤J → (J:ℝ)≤(k:ℝ)^2 → 1≤k → log k≤L → 1≤L →
      ((r+1:ℕ):ℝ)≤U*L → let d : ℝ := r+1
      0<cellLog C J r (γ/d) ∧ cellLog C J r (γ/d) ≤ K*L := by
  let K := |log C|+|log γ|+2+3*U
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro J k r L hJ hJ' hk hk' hL hd d
  have hJ₀ : 0<(J:ℝ) := by exact_mod_cast (by omega : 0<J)
  have hk₀ : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hd₀ : 1≤d := by dsimp [d]; linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hd' : 0<d := by linarith
  have hC' : 0<C := by linarith
  let N : ℝ := Fintype.card (PatternIndex r)
  have hN : N=(2:ℝ)^r := by simp [N,PatternIndex]
  have hN₀ : 1≤N := by rw [hN]; exact one_le_pow₀ (by norm_num)
  have hlog : cellLog C J r (γ/d)=log C+log J+log N+2*log d-log γ := by
    change log (C*J*N*(r+1:ℕ)/(γ/d))=_
    push_cast; change log (C*J*N*d/(γ/d))=_
    rw [Real.log_div (by positivity) (div_ne_zero hγ.ne' hd'.ne'),Real.log_div hγ.ne' hd'.ne',
      Real.log_mul (by positivity) hd'.ne',Real.log_mul (by positivity) (by linarith : N≠0),Real.log_mul hC'.ne' hJ₀.ne']; ring
  have hj := Real.log_le_log hJ₀ hJ'
  rw [Real.log_pow] at hj
  norm_num at hj
  have hN' : log N≤d := by
    rw [hN,Real.log_pow]
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    dsimp only [d]; nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) r)]
  have hdlog := Real.log_le_sub_one_of_pos hd'
  have hhC := mul_le_mul_of_nonneg_left hL (abs_nonneg (log C))
  have hhγ := mul_le_mul_of_nonneg_left hL (abs_nonneg (log γ))
  have hjpos := Real.log_nonneg (show (1:ℝ)≤J by exact_mod_cast hJ)
  have hnpos := Real.log_nonneg hN₀
  have hdpos := Real.log_nonneg hd₀
  have hγlog := Real.log_nonpos hγ.le hγ'
  have hcpos := Real.log_pos (by linarith : 1<C)
  rw [hlog]
  push_cast at hd
  change d≤U*L at hd
  dsimp only [K]
  constructor <;> linarith only [hcpos,hjpos,hnpos,hdpos,hγlog,hj,hk',hN',hdlog,hd,
    hhC,hhγ,le_abs_self (log C),neg_le_abs (log γ)]

theorem threshold_bound {r J : ℕ} {C γ U K L : ℝ} (hU : 0<U) (hK : 0<K) (hL : 0<L)
    (hd : ((r+1:ℕ):ℝ)≤U*L) (hl : 0<cellLog C J r (γ/(r+1:ℕ)))
    (hl' : cellLog C J r (γ/(r+1:ℕ)) ≤ K*L)
    (hN : 200*U*K*L^2 ≤ (Fintype.card (PatternIndex r):ℝ)) :
    let m := cellThreshold C J r (γ/(r+1:ℕ))
    0<m ∧ (Fintype.card (PatternIndex r):ℝ) ≤ 200*U*K*L^2*m := by
  intro m
  let A := 100*((r+1:ℕ):ℝ)*cellLog C J r (γ/(r+1:ℕ))
  let N : ℝ := Fintype.card (PatternIndex r)
  have hA : 0<A := by dsimp [A]; positivity
  have hB := mul_le_mul hd hl' hl.le (mul_nonneg hU.le hL.le)
  have hAN : 2*A≤N := by dsimp only [A,N]; linarith only [hN,hB]
  have hx : 2≤N/A := (le_div_iff₀ hA).mpr hAN
  have hm := Nat.lt_floor_add_one (N/A)
  change N/A<(m:ℝ)+1 at hm
  have hm' : (1:ℝ)≤m := by linarith
  have h₂ := (div_lt_iff₀ hA).mp hm
  have ha : A≤100*U*K*L^2 := by dsimp only [A]; linarith only [hB]
  have h₃ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) m)
  have h₄ := mul_le_mul_of_nonneg_right hm' hA.le
  exact ⟨by exact_mod_cast (show (0:ℝ)<m by linarith),by change N≤_; linarith only [h₂,h₃,h₄]⟩

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset

theorem input_level_bounds {B : ℕ} {R δ : ℝ} (hR : 512≤R) (hB : (B:ℝ)≤R^2) (hδ : 0≤δ) (hδ' : δ≤1/64) :
    2*R^2≤level B R (1/64) δ ∧ level B R (1/64) δ≤4*R^2 := by
  have hh := gamma_bounds hR hB
  have he := mul_nonneg hδ (sub_nonneg.mpr hδ')
  dsimp only [level,gammaSq] at *
  constructor <;> nlinarith only [hh.1,hR,hB,hδ',he,sq_nonneg δ,sq_nonneg R,
    mul_nonneg (show 0≤R by linarith) (show 0≤R-4 by linarith)]

theorem signal_scale (z : ℝ) (hz : 1≤z) :
    ∃ b : ℝ, 0<b ∧ ∀ R δ A : ℝ, 0<R → 0≤δ → 2*R^2≤A → A≤4*R^2 →
      b*R^(z-1)*δ ≤ cellSignal (z/2) R δ A := by
  let a := z/2-1
  let b := min 1 ((4:ℝ)^a)
  have hb : 0<b := lt_min zero_lt_one (by positivity)
  have hz' : 0<z := by linarith
  refine ⟨z/2*b,by positivity,?_⟩
  intro R δ A hR hδ hA hA'
  have hR₂ := sq_pos_of_pos hR
  let u := A/R^2
  have h₁ : 1≤u := (le_div_iff₀ hR₂).mpr (by linarith)
  have h₂ : u≤4 := (div_le_iff₀ hR₂).mpr hA'
  have hu : 0<u := by linarith
  have hlow : b≤u^a := by
    by_cases he : 0≤a
    · exact (min_le_left _ _).trans (Real.one_le_rpow h₁ he)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hu h₂ (le_of_not_ge he))
  have hpow : R^(z-1)=R*(R^2)^a := by
    rw [← Real.rpow_natCast_mul hR.le,show R*R^((2:ℕ)*a)=R^(1:ℝ)*R^((2:ℕ)*a) by rw [Real.rpow_one],← Real.rpow_add hR]
    congr 1; dsimp only [a]; push_cast; ring
  have hAeq : A=R^2*u := by dsimp only [u]; field_simp
  dsimp only [cellSignal]; change _ ≤ z/2*R*δ*A^a
  rw [hpow,hAeq,Real.mul_rpow hR₂.le hu.le]
  have hp := mul_le_mul_of_nonneg_right hlow (show 0≤z/2*R*δ*(R^2)^a by positivity)
  linarith only [hp]

theorem precision_scale {z C U γ : ℝ} (hz : 1≤z) (hC : 0<C) (hU : 0<U) (hγ : 0<γ) :
    ∃ a : ℝ, 0<a ∧ ∀ {H B f r : ℕ} {R ε L : ℝ},
      512≤R → (B:ℝ)≤R^2 → (H:ℝ)≤2*R^z → 0<ε → 1≤L →
      ((f+1:ℕ):ℝ)≤U*L → ((r+1:ℕ):ℝ)≤U*L → γ≤1/64 →
      let d : ℝ := (r+1:ℕ)
      let N : ℝ := Fintype.card (PatternIndex r)
      let δ := γ/d
      ε*R*sqrt N*d^4*sqrt L≤a →
      8*C*(1+sqrt (f+1:ℕ)+sqrt (r+1:ℕ))*ε*H*N ≤ cellForcedError r (z/2) R δ (level B R (1/64) δ) := by
  obtain ⟨b,hb,hscale⟩ := signal_scale z hz
  let S := 1+2*sqrt U
  have hS : 0<S := by dsimp [S]; positivity
  let a := b*γ/(1600*C*S)
  refine ⟨a,by dsimp [a]; positivity,?_⟩
  intro H B f r R ε L hR hB hH hε hL hf hd hγ' d N δ hprec
  have hr : 0<R := by linarith
  have hd1 : 1≤d := by dsimp only [d]; exact_mod_cast (by omega : 1≤r+1)
  have hd' : 0<d := by linarith
  have hδ : 0<δ := div_pos hγ hd'
  have hδ' : δ≤1/64 := (div_le_iff₀ hd').mpr (by linarith)
  have hA := input_level_bounds hR hB hδ.le hδ'
  have hs := hscale R δ _ hr hδ.le hA.1 hA.2
  have hF := dimension_factor (Nat.cast_nonneg (α:=ℝ) (f+1)) (Nat.cast_nonneg (α:=ℝ) (r+1)) hU.le hL hf hd
  let F := 1+sqrt (f+1:ℕ)+sqrt (r+1:ℕ)
  change F≤S*sqrt L at hF
  have hN : 0<N := by dsimp only [N]; positivity
  have hNs := Real.sq_sqrt hN.le
  have hsqrt : 0<sqrt N := Real.sqrt_pos.mpr hN
  have hRz : R^z=R^(z-1)*R := by rw [← Real.rpow_add_one hr.ne',sub_add_cancel]
  have hH' := mul_le_mul hF hH (Nat.cast_nonneg H) (mul_nonneg hS.le (sqrt_nonneg _))
  have hp := (le_div_iff₀ (by positivity : 0<1600*C*S)).mp hprec
  have hp' := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hr.le (z-1))
  have hh := mul_le_mul_of_nonneg_right hH' (show 0≤800*C*ε*sqrt N*d^4 by positivity)
  rw [hRz] at hh
  dsimp only [cellForcedError]
  change 8*C*F*ε*H*N ≤ cellSignal _ _ _ _*sqrt N/(100*d^3)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right (a:=d) _ hd'
  have hfinish := mul_le_mul_of_nonneg_right hs (mul_nonneg hsqrt.le hd'.le)
  have hδd : δ*d=γ := div_mul_cancel₀ _ hd'.ne'
  have hp'' : 8*C*F*ε*H*sqrt N*(100*d^3)*d ≤ b*γ*R^(z-1) := by linarith only [hh,hp']
  have hfinal := mul_le_mul_of_nonneg_right hp'' hsqrt.le
  calc
    _ = (8*C*F*ε*H*sqrt N*(100*d^3)*d)*sqrt N := by
      calc
        _ = (8*C*F*ε*H*(100*d^3)*d)*(sqrt N)^2 := by rw [hNs]; ring
        _ = _ := by ring
    _ ≤ (b*γ*R^(z-1))*sqrt N := hfinal
    _ ≤ _ := by rw [← hδd]; linarith only [hfinish]

end CapacitatedCoresets.FineCloud
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Finset Real

private def agreementCount {d : ℕ} (x y : Fin d → Bool) :=
  (univ.filter fun i => x i = y i).card

private theorem agreementCount_comm {d : ℕ} (x y : Fin d → Bool) : agreementCount x y = agreementCount y x := by
  simp only [agreementCount, eq_comm (a:=x _) (b:=y _)]

private theorem agreementCount_moment {d : ℕ} (x : Fin d → Bool) :
    ∑ y : Fin d → Bool, (2:ℕ)^(agreementCount x y) = 3^d := by
  have h (y : Fin d → Bool) : 2^(agreementCount x y) =
      ∏ i, (if x i = y i then 2 else (1:ℕ)) := by
    simp [prod_ite,agreementCount]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i b => if x i = b then (2:ℕ) else 1)]
  have h' (i : Fin d) : (∑ b : Bool, if x i = b then (2:ℕ) else 1) = 3 := by
    cases hx : x i <;> simp [Fintype.sum_bool]
  simp only [h',prod_const,card_univ,Fintype.card_fin]

private theorem extend_rows {m n : ℕ} (hn : 0 < n) (hm : m ≤ 2^n)
    (f : Fin m → Fin (8*n) → Bool) :
    ∃ x : Fin (8*n) → Bool, ∀ i, agreementCount (f i) x ≤ 6*n := by
  have hlt : m*3^(8*n) < 2^(8*n)*2^(6*n) := by
    calc
      _ ≤ 2^n*3^(8*n) := Nat.mul_le_mul_right _ hm
      _ = (2*3^8)^n := by rw [mul_pow,pow_mul]
      _ < ((2^8)*(2^6))^n := Nat.pow_lt_pow_left (by decide) hn.ne'
      _ = _ := by rw [mul_pow,pow_mul,pow_mul]
  have hs : (∑ x : Fin (8*n) → Bool, ∑ i, 2^(agreementCount (f i) x)) <
      ∑ _x : Fin (8*n) → Bool, (2:ℕ)^(6*n) := by
    rw [sum_comm]; simp [agreementCount_moment, hlt]
  obtain ⟨x,_,hx⟩ := exists_lt_of_sum_lt hs
  refine ⟨x,fun i => ?_⟩
  have hsum := single_le_sum (f:=fun j => 2^(agreementCount (f j) x)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  by_contra! h
  exact (not_le_of_gt (hsum.trans_lt hx)) (Nat.pow_le_pow_right (by decide) h.le)

private theorem pack_rows (n : ℕ) (hn : 0 < n) (q : ℕ) (hq : q ≤ 2^n) :
    ∃ f : Fin q → Fin (8*n) → Bool, ∀ i j, i ≠ j → agreementCount (f i) (f j) ≤ 6*n := by
  induction q with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    obtain ⟨x,hx⟩ := extend_rows hn (show m ≤ 2^n by omega) f
    refine ⟨Fin.cons x f, ?_⟩
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · intro _; simpa [agreementCount_comm x] using hx b
    · simp [hx]
    · simpa using hf a b

private theorem sign_inner {d : ℕ} (x y : Fin d → Bool) :
    dot (gridSigns x 1) (gridSigns y 1) = (2*(agreementCount x y : ℝ)-d)/d := by
  have h (i : Fin d) : gridSigns x 1 i*gridSigns y 1 i =
      ((if x i = y i then 2 else 0)-1)/(d:ℝ) := by
    dsimp only [gridSigns]
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg d)]
    cases x i <;> cases y i <;> norm_num [cubeSign]
  unfold dot
  simp_rw [h]
  rw [← sum_div,sum_sub_distrib]
  simp [agreementCount,sum_ite, mul_comm]

theorem separated_row_directions (q : ℕ) (hq : 1 ≤ q) :
    ∃ d : ℕ, (d:ℝ) ≤ 8*(Real.log q/Real.log 2+2) ∧
      ∃ f : Fin q → Euclidean d, (∀ i, normSq (f i) = 1) ∧
      ∀ i j, i ≠ j → dot (f i) (f j) ≤ 1/2 := by
  let b := Real.log q/Real.log 2
  let n := ⌈b⌉₊+1
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 ≤ b := div_nonneg (Real.log_nonneg hq') hl.le
  have hn : 0 < n := by dsimp [n]; omega
  have hqn : q ≤ 2^n := by
    have h : Real.log q ≤ (n:ℝ)*Real.log 2 := by
      apply (div_le_iff₀ hl).mp
      exact (Nat.le_ceil b).trans (by dsimp only [n]; push_cast; linarith)
    have he := Real.exp_le_exp.mpr h
    rw [Real.exp_log (by linarith : 0 < (q:ℝ)), Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
    exact_mod_cast he
  haveI : NeZero (8*n) := ⟨by omega⟩
  obtain ⟨v,hv⟩ := pack_rows n hn q hqn
  refine ⟨8*n, ?_, fun i => gridSigns (v i) 1, ?_, ?_⟩
  · dsimp only [n]; push_cast
    linarith only [Nat.ceil_lt_add_one hb,show b = Real.log q / Real.log 2 from rfl]
  · intro i; simpa [normSq] using gridSigns_norm_sq (v i) (1:ℝ)
  · intro i j hij
    rw [sign_inner,div_le_iff₀ (by positivity)]
    have h := hv i j hij
    have h' : (agreementCount (v i) (v j):ℝ) ≤ 6*(n:ℝ) := by exact_mod_cast h
    push_cast; linarith

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real

theorem lemma11_5_baseline {z : ℝ} (hz : 1 ≤ z) (k : ℕ) (hk : 2 ≤ k) {ε : ℝ}
    (hε : 0<ε) (hε₁ : ε<1) :
    DistinctUnconstrainedHardInstance k z ε ((1/1024:ℝ)*baselineRate k ε) :=
  PriceCapacities.LowerBound.lemma_11_5_baseline hz k hk hε hε₁

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Real

theorem unconstrained_coarse_regime {z ε : ℝ} {k : ℕ} (hε : 0 < ε)
    (hkε : ε^(-(z+2)) ≤ k) : unconstrainedRate z k ε ≤ coarseRate z k ε := by
  unfold unconstrainedRate coarseRate
  rw [min_eq_right hkε]
  calc
    _ ≤ (k:ℝ)*ε^(-2:ℝ)*ε^(-z) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hε]; ring_nf

theorem unconstrained_fine_regime {z ε : ℝ} (k : ℕ) (hk : 0 < k) (hz : 1 ≤ z)
    (hε : 0 < ε) (hkε : (k:ℝ) ≤ ε^(-(z+2))) :
    unconstrainedRate z k ε ≤ coarseRate z k ε / (ε*(k:ℝ)^((z+2)⁻¹))^2 := by
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  have hz₀ : z+2 ≠ 0 := by linarith
  have hpow : (k:ℝ)^(z/(z+2))*((k:ℝ)^((z+2)⁻¹))^2 = k := by
    rw [← Real.rpow_mul_natCast hk₀.le, ← Real.rpow_add hk₀]
    rw [show z/(z+2)+(z+2)⁻¹*(2:ℕ) = 1 by push_cast; field_simp, Real.rpow_one]
  unfold unconstrainedRate coarseRate
  rw [min_eq_left hkε]
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  apply (le_div_iff₀ (by positivity)).mpr
  rw [Real.rpow_neg hε.le, Real.rpow_two,mul_pow]
  field_simp
  simpa only [one_div] using hpow.le

theorem unconstrained_bounded_k {z K ε : ℝ} (k : ℕ) (hk : 2 ≤ k) (hz : 1 ≤ z)
    (hε : 0 < ε) (hε₁ : ε < 1) (hkK : (k:ℝ) ≤ K) :
    DistinctUnconstrainedHardInstance k z ε (unconstrainedRate z k ε / (1024*K)) := by
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hK : 0 < K := by linarith
  have hs : z/(z+2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hpow : (k:ℝ)^(z/(z+2)) ≤ K :=
    (Real.rpow_le_rpow_of_exponent_le hk₁ hs).trans (by simpa using hkK)
  apply (lemma11_5_baseline hz k hk hε hε₁).mono
  apply (div_le_iff₀ (by positivity)).mpr
  unfold unconstrainedRate baselineRate
  have H := mul_le_mul_of_nonneg_left ((min_le_right (ε^(-z)) _).trans hpow)
    (show 0 ≤ (k:ℝ)*ε^(-2:ℝ) by positivity)
  linarith only [H]

theorem unconstrained_missing_cloud {z ε C c : ℝ} (k p : ℕ) (hk : 2 ≤ k)
    (hz : 1 ≤ z) (hε : 0 < ε) (hε₁ : ε < 1) (hc : 0 ≤ c) (hC : 0 < C)
    (hkε : (k:ℝ) ≤ ε^(-(z+2)))
    (hscale : 1 ≤ C * logScale k ε^p * (ε*(k:ℝ)^((z+2)⁻¹))^2)
    (coarse : DistinctUnconstrainedHardInstance k z ε (c*coarseRate z k ε)) :
    DistinctUnconstrainedHardInstance k z ε (logLower (c/C) p k ε (unconstrainedRate z k ε)) := by
  have hlog := logScale_pos k (by omega) ε hε hε₁.le
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  let S := (ε*(k:ℝ)^((z+2)⁻¹))^2
  have hS : 0 < S := by dsimp [S]; positivity
  have hrate := unconstrained_fine_regime k (by omega) hz hε hkε
  have hcoarse : 0 ≤ coarseRate z k ε := by unfold coarseRate; positivity
  have hinv : 1/S ≤ C*logScale k ε^p := (div_le_iff₀ hS).mpr hscale
  have hR : unconstrainedRate z k ε ≤ coarseRate z k ε*(C*logScale k ε^p) := by
    apply hrate.trans
    change coarseRate z k ε/S ≤ _
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by simpa using hinv) hcoarse
  apply coarse.mono
  unfold logLower
  apply (div_le_iff₀ (pow_pos hlog _)).mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ hC]
  linarith only [mul_le_mul_of_nonneg_left hR hc]

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Finset Real

theorem distinct_to_integral {k : ℕ} {z ε b : ℝ} (h : DistinctUnconstrainedHardInstance k z ε b) :
    MultisetUnconstrainedHardInstance k z ε b := by
  obtain ⟨d,S,hQ⟩ := h
  exact ⟨d,WeightedPointSet.ofFinset S,WeightedPointSet.ofFinset_integral S,hQ⟩

theorem integral_bound_mono {k : ℕ} {z ε a b : ℝ} (h : MultisetUnconstrainedHardInstance k z ε b) (hab : a≤b) :
    MultisetUnconstrainedHardInstance k z ε a := by
  obtain ⟨d,P,hP,hQ⟩ := h
  exact ⟨d,P,hP,fun Q hc => hab.trans (hQ Q hc)⟩

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets.FineCloud
open Real Finset

private theorem row_choice (q k : ℕ) (hq : 0<q) (hk : q≤k) (L : ℝ) (hL : 1≤L) (hlog : log k≤L) :
    ∃ f : ℕ, ((f+1:ℕ):ℝ) ≤ (8/Real.log 2+16)*L ∧
      ∃ rows : Fin q → Euclidean (f+1), (∀ i, normSq (rows i)=1) ∧
        ∀ i l, i≠l → dot (rows i) (rows l)≤1/2 := by
  obtain ⟨f,hf,rows,hr,hs⟩ := separated_row_directions q hq
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hh := (Real.log_le_log hq' (by exact_mod_cast hk : (q:ℝ)≤k)).trans hlog
  cases f with
  | zero =>
    let i : Fin q := ⟨0,hq⟩
    have h := hr i
    simp [normSq,dot] at h
  | succ f =>
    refine ⟨f,?_,rows,hr,hs⟩
    have ht := div_le_div_of_nonneg_right hh (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    simp only [div_eq_mul_inv] at hf ht ⊢
    linarith only [hf,ht,hL]

theorem fine_alternative (hard : Lemma11_3GeneralStatement) (z : ℝ) (hz : 1≤z) :
    ∃ R₀ C c : ℝ, 512≤R₀ ∧ 0<C ∧ 0<c ∧ ∀ (k : ℕ) (R ε : ℝ),
      64≤k → R₀≤R → R^(z+2)=(k:ℝ)/4096 → 0<ε → ε<1 →
      let L := logScale k ε
      1≤C*(ε*R)^2*L^12 ∨
        MultisetUnconstrainedHardInstance k z ε (c*(k:ℝ)^2/((ε*R)^2*L^12)) := by
  classical
  obtain ⟨c₀,κ,C,ell,hc₀,hc₀',hκ,hC,hell,d₀,hd₀,hhard⟩ := hard z hz
  obtain ⟨G,hG,hgrid⟩ := grid_lower z hz
  let R₀ := max 512 ell
  let γ := min κ (c₀/100)
  have hγ : 0<γ := lt_min hκ (by positivity)
  have hγ' : γ≤1/64 := (min_le_right _ _).trans (by linarith)
  let U := (8/Real.log 2+16)+(2/Real.log 2+1)
  have hlog₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hU : 0<U := by dsimp [U]; positivity
  obtain ⟨K,hK,hlog⟩ := log_bound hC hγ (hγ'.trans (by norm_num)) hU
  obtain ⟨a,ha,hprecision⟩ := precision_scale hz hG hU hγ
  let B₀ := 200*U*K
  have hB₀ : 0<B₀ := by dsimp [B₀]; positivity
  obtain ⟨C₁,c,hC₁,hc,hdim⟩ := section11_cloud_dimension d₀ ha hB₀
  let b := c/(32*524288*B₀)
  refine ⟨R₀,C₁,b,le_max_left _ _,hC₁,by dsimp only [b]; positivity,?_⟩
  intro k R ε hk hR hscale hε hε' L
  have hR₀ := (le_max_left _ _).trans hR
  have hr : 0<R := by linarith
  have hL : 1≤L := logScale_ge_one k (by omega) ε hε hε'.le
  have hL' : 0<L := by linarith
  have hk' : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hlogk : log k ≤ L := by
    have he : (k:ℝ)≤k/ε := (le_div_iff₀ hε).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hε'.le hk'.le])
    have hh := Real.log_le_log hk' he
    dsimp only [L,logScale]; linarith
  let H := ⌈R^z⌉₊
  let B := ⌊R^2⌋₊
  let q := k/32
  let J := H*q*B
  obtain ⟨hH,hB,hq,hBR,hHR,hHR',hcap,hJ,hJ'⟩ := fine_grid_counts hz hR₀ k hk hscale
  haveI : NeZero H := ⟨by change ⌈R^z⌉₊≠0; omega⟩
  haveI : NeZero B := ⟨Nat.ne_of_gt hB⟩
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨f,hf,rows,hrow,hsep⟩ := row_choice q k hq (by dsimp only [q]; omega) L hL hlogk
  have hf' : ((f+1:ℕ):ℝ)≤U*L := hf.trans (mul_le_mul_of_nonneg_right (by
    dsimp only [U]; linarith only [div_nonneg (by norm_num : 0≤(2:ℝ)) hlog₂.le]) hL'.le)
  let t := ε*R
  have ht : 0<t := mul_pos hε hr
  have hte : t⁻¹≤Real.exp L := by
    apply le_trans _ (grid_log_exp (by omega : 1≤k) hε)
    rw [← one_div]; apply div_le_div_of_nonneg_left zero_le_one hε
    dsimp only [t]; nlinarith only [mul_le_mul_of_nonneg_left (show 1≤R by linarith) hε.le]
  rcases hdim t L ht hL hte with h | ⟨j,hj,hd,hn,hp,hsc⟩
  · exact Or.inl h
  right
  let r := 2*j+1
  let d : ℝ := (r+1:ℕ)
  let N : ℝ := Fintype.card (PatternIndex r)
  let δ := γ/d
  have hd₁ : 1≤d := by dsimp only [d]; exact_mod_cast (by omega : 1≤r+1)
  have hdpos : 0<d := by linarith
  have hδ : 0<δ := div_pos hγ hdpos
  have hδ' : δ≤1/64 := (div_le_iff₀ hdpos).mpr (by linarith)
  have hnId : N=(2:ℝ)^(2*j+1) := by simp [N,r,PatternIndex]
  change d≤(2/Real.log 2+1)*L at hd
  rw [← hnId] at hn hp hsc
  change t*sqrt N*d^4*sqrt L≤a at hp
  change c≤N*t^2*L^10 at hsc
  have hd' : d≤U*L := hd.trans (mul_le_mul_of_nonneg_right (by
    dsimp only [U]; linarith only [div_nonneg (by norm_num : 0≤(8:ℝ)) hlog₂.le]) hL'.le)
  have hJ₀ : 1≤J := by dsimp [J]; exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) hq) hB)
  have hl := hlog hJ₀ hJ' (by omega) hlogk hL hd'
  dsimp only at hl
  rw [← Nat.cast_add_one] at hl
  change 0<cellLog C J r δ ∧ cellLog C J r δ≤K*L at hl
  have hthreshold := threshold_bound hU hK hL' hd' hl.1 hl.2 hn
  let m := cellThreshold C J r δ
  change 0<m ∧ N≤B₀*L^2*m at hthreshold
  have hA := input_level_bounds hR₀ hBR hδ.le hδ'
  obtain ⟨w,hw,hh⟩ := hhard r (by exact ⟨j+1,by dsimp [r]; omega⟩) (by dsimp [r]; omega)
    R δ (level B R (1/64) δ) ((le_max_right _ _).trans hR) hδ
    (div_le_div_of_nonneg_right (min_le_left _ _) hdpos.le) hA.1 hA.2 J hJ₀
  have hδc : δ≤c₀/(100*(r+1:ℕ)) := by
    change γ/d≤c₀/(100*d)
    apply (div_le_div_iff₀ hdpos (by positivity)).mpr
    have hh := (le_div_iff₀ (by norm_num : (0:ℝ)<100)).mp (min_le_right κ (c₀/100))
    linarith only [mul_le_mul_of_nonneg_right hh hdpos.le]
  have hεp := hprecision hR₀ hBR hHR' hε hL hf' hd' hγ'
  have hη : 0<cellForcedError r (z/2) R δ (level B R (1/64) δ) := by
    unfold cellForcedError cellSignal
    have hz' : 0<z := by linarith
    have hA' : 0<level B R (1/64) δ := lt_of_lt_of_le (by positivity) hA.1
    positivity
  have hlower := hgrid H B q f r k m R ε δ c₀ _ rows w hR₀ hBR hHR hH hcap hε hε'.le hδ.le hδ' hc₀.le hc₀'.le hδc
    hrow hsep hw hh hη hthreshold.1 (hεp hp)
  apply integral_bound_mono hlower
  change b*(k:ℝ)^2/(t^2*L^12)≤((J*m:ℕ):ℝ)/32
  push_cast
  apply (div_le_iff₀ (by positivity)).mpr
  dsimp only [b]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hc₁ := mul_le_mul_of_nonneg_right hsc (sq_nonneg (k:ℝ))
  have hc₂ := mul_le_mul hJ hthreshold.2 (show 0≤N by dsimp only [N]; positivity) (by positivity)
  have hc₃ := mul_le_mul_of_nonneg_right hc₂ (show 0≤t^2*L^10 by positivity)
  linarith only [hc₁,hc₃]

end CapacitatedCoresets.FineCloud
end
end

section
namespace CapacitatedCoresets

theorem lemma11_5_complete : Lemma11_5Statement :=
  PriceCapacities.LowerBound.lemma_11_5

end CapacitatedCoresets
end

section
noncomputable section
namespace CapacitatedCoresets
open Real Finset

theorem unconstrained_multiset_bound (hard : Lemma11_3GeneralStatement) (ranges : Lemma11_5Statement) :
    Theorem11_1MultisetStatement := by
  intro z hz
  obtain ⟨R₀,C,b,hR₀,hC,hb,hfine⟩ := FineCloud.fine_alternative hard z hz
  obtain ⟨a,ha,hend⟩ := ranges z hz
  let K := 4096*R₀^(z+2)+64
  have hR₀' : 0<R₀ := by linarith
  have hK : 0<K := by dsimp only [K]; positivity
  let c := min b (min a (min (a/C) (1/(1024*K))))
  have hc : 0<c := lt_min hb (lt_min ha (lt_min (div_pos ha hC) (by positivity)))
  have hcb : c≤b := min_le_left _ _
  have hca : c≤a := (min_le_right _ _).trans (min_le_left _ _)
  have hCc : c≤a/C := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKc : c≤1/(1024*K) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c,hc,12,?_⟩
  intro k hk ε hε hε'
  let L := logScale k ε
  let X := unconstrainedRate z k ε
  have hx : 0≤X := unconstrainedRate_nonneg z k ε hε.le
  have hL : 1≤L := logScale_ge_one k (by omega) ε hε hε'.le
  have hL₀ : 0<L := by linarith
  have hL' : 1≤L^12 := one_le_pow₀ hL
  have hlower : logLower c 12 k ε X≤c*X := by
    apply div_le_self (mul_nonneg hc.le hx) hL'
  by_cases hsmall : (k:ℝ)≤K
  · apply distinct_to_integral ((unconstrained_bounded_k k hk hz hε hε' hsmall).mono (hlower.trans ?_))
    exact (mul_le_mul_of_nonneg_right hKc hx).trans_eq (by ring)
  have hk₀ : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hz₂ : 0<z+2 := by linarith
  let R := ((k:ℝ)/4096)^((z+2)⁻¹)
  have hr : 0<R := Real.rpow_pos_of_pos (by positivity) _
  have hpow : R^(z+2)=(k:ℝ)/4096 := by
    dsimp only [R]; rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ hz₂.ne',Real.rpow_one]
  have hR : R₀≤R := by
    by_contra! hh
    have ht := Real.rpow_lt_rpow hr.le hh hz₂
    rw [hpow] at ht; dsimp only [K] at hsmall; linarith
  have hk64 : 64≤k := by
    have hh : (64:ℝ)<k := by dsimp only [K] at hsmall; linarith only [lt_of_not_ge hsmall,Real.rpow_nonneg hR₀'.le (z+2)]
    exact_mod_cast hh.le
  obtain ⟨hcoarse,_⟩ := hend k hk ε hε hε'
  rcases le_total (ε^(-(z+2))) (k:ℝ) with he | he
  · have hh := unconstrained_coarse_regime hε he
    apply distinct_to_integral (hcoarse.mono (hlower.trans ?_))
    exact (mul_le_mul_of_nonneg_right hca hx).trans (mul_le_mul_of_nonneg_left hh ha.le)
  have hR' : R≤(k:ℝ)^((z+2)⁻¹) := Real.rpow_le_rpow (by positivity)
    (show (k:ℝ)/4096≤k by linarith) (inv_nonneg.mpr hz₂.le)
  have ht := mul_le_mul_of_nonneg_left hR' hε.le
  have ht' := pow_le_pow_left₀ (mul_nonneg hε.le hr.le) ht 2
  rcases hfine k R ε hk64 hR hpow hε hε' with h | h
  · have hscale : 1≤C*L^12*(ε*(k:ℝ)^((z+2)⁻¹))^2 := by
      change 1≤C*(ε*R)^2*L^12 at h
      linarith only [h,mul_le_mul_of_nonneg_left ht' (show 0≤C*L^12 by positivity)]
    apply distinct_to_integral ((unconstrained_missing_cloud k 12 hk hz hε hε' ha.le hC he hscale hcoarse).mono ?_)
    exact logLower_mono_constant _ _ _ _ _ _ hL₀.le hx hCc
  · apply integral_bound_mono h
    have hh := unconstrained_fine_regime k (by omega) hz hε he
    have hs : coarseRate z k ε=(k:ℝ)^2 := by rw [coarseRate,min_eq_left he,pow_two]
    rw [hs] at hh
    have hrate : X*(ε*R)^2≤(k:ℝ)^2 := by
      have h := (le_div_iff₀ (by positivity : 0<(ε*(k:ℝ)^((z+2)⁻¹))^2)).mp hh
      exact (mul_le_mul_of_nonneg_left ht' hx).trans h
    have h₁ := mul_le_mul_of_nonneg_left hrate hc.le
    have h₂ := mul_le_mul_of_nonneg_right hcb (sq_nonneg (k:ℝ))
    change c*X/L^12 ≤ b*(k:ℝ)^2/((ε*R)^2*L^12)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right h₁ (pow_nonneg hL₀.le 12),
      mul_le_mul_of_nonneg_right h₂ (pow_nonneg hL₀.le 12)]

theorem theorem11_1_multiset_complete : Theorem11_1MultisetStatement :=
  unconstrained_multiset_bound lemma11_3_general lemma11_5_complete

theorem theorem11_1_complete : Theorem11_1Statement :=
  theorem11_1_distinct_of_multiset theorem11_1_multiset_complete

end CapacitatedCoresets
end
end

open CapacitatedCoresets
theorem solution : ∀ z : ℝ, 1 ≤ z → ∃ c : ℝ, 0 < c ∧ ∃ p : ℕ,
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
      DistinctUnconstrainedHardInstance k z ε
        (c * ((k : ℝ) * ε ^ (-2 : ℝ) * min (ε ^ (-z)) ((k : ℝ) ^ (z / (z + 2))))
          / (1 + Real.log ((k : ℝ) / ε)) ^ p) := CapacitatedCoresets.theorem11_1_complete
