-- Prove2me | solution 1 for PriceCapacities.LowerBound.lemma_11_5_baseline
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-28T12:18:28.538112+00:00
-- url     : https://prove2.me/submissions/e23b7816-9595-44a4-a35e-70124f7ef4fa

import Definitions.hex_c8.hex_93.Def_PriceCapacities_LowerBound_UnconstrainedModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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

theorem dot_smul_right (c : ℝ) (x y : I → ℝ) : dot x (c • y) = c * dot x y := by
  simp [dot, ← Finset.mul_sum, mul_left_comm]

theorem dot_neg_left (x y : I → ℝ) : dot (-x) y = -dot x y := by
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

@[simp] theorem average_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    average (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average, h]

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

theorem cubeSign_sq (b : Bool) : cubeSign b ^ 2 = 1 := by
  cases b <;> norm_num [cubeSign]

theorem pattern_card (r : ℕ) : Fintype.card (PatternIndex r) = 2 ^ r := by
  simp [PatternIndex]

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

def indexedSites (p : I → X) : Finset X := Finset.univ.image p

@[simp] theorem mem_indexedSites (p : I → X) (x : X) :
    x ∈ indexedSites p ↔ ∃ i, p i = x := by simp [indexedSites]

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

def reserveBlockVector {d r : ℕ} (e : Euclidean r) : Fin d ⊕ Fin r → ℝ
  | .inl _ => 0
  | .inr i => e i

theorem reserveBlockVector_normSq {d r : ℕ} (e : Euclidean r) :
    normSq (reserveBlockVector (d := d) e) = normSq e := by
  simp [normSq, dot, reserveBlockVector, Fintype.sum_sum_type]

theorem reserveBlockVector_dot {d r : ℕ} (e : Euclidean r) (x : Fin d ⊕ Fin r → ℝ) :
    dot (reserveBlockVector e) x = dot e (fun i => x (.inr i)) := by
  simp [dot, reserveBlockVector, Fintype.sum_sum_type]

theorem exists_reserved_unit (d r : ℕ)
    (P Q : WeightedPointSet (Euclidean (Fintype.card (Fin d ⊕ Fin r))))
    (hP : ∀ p ∈ P.support, ∀ i : Fin r,
      fromCoordinates (V := Fin d ⊕ Fin r) p (.inr i) = 0)
    (hQ : Q.supportSize < r) :
    ∃ e : Euclidean (Fintype.card (Fin d ⊕ Fin r)), normSq e = 1 ∧
      (∀ p ∈ P.support, dot e p = 0) ∧ (∀ q ∈ Q.support, dot e q = 0) := by
  let v : Q.support → Euclidean r := fun q i =>
    fromCoordinates (V := Fin d ⊕ Fin r) q (.inr i)
  have hcard : Fintype.card Q.support < r := by
    simpa only [Fintype.card_coe, WeightedPointSet.supportSize] using hQ
  obtain ⟨e₀, he₀, horth⟩ := exists_unit_orthogonal v hcard
  refine ⟨toCoordinates (reserveBlockVector (d := d) e₀), ?_, ?_, ?_⟩
  · rw [normSq_toCoordinates, reserveBlockVector_normSq, he₀]
  · intro p hp
    rw [dot_toCoordinates_left, reserveBlockVector_dot]
    unfold dot
    apply Finset.sum_eq_zero
    intro i hi
    change e₀ i * fromCoordinates (V := Fin d ⊕ Fin r) p (.inr i) = 0
    rw [hP p hp i, mul_zero]
  · intro q hq
    rw [dot_toCoordinates_left, reserveBlockVector_dot]
    exact horth ⟨q, hq⟩

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {A I J T : Type*}
variable [Fintype A] [Fintype I] [Fintype J] [Fintype T]

theorem normSq_neg {d : ℕ} (v : Euclidean d) : normSq (-v) = normSq v := by
  simp [normSq, dot]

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

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real

theorem null_orthonormal_family {I : Type*} [Fintype I] {d : ℕ} (x : I → Euclidean d) (n : ℕ)
    (h : Fintype.card I+n≤d) :
    ∃ v : Fin n → Euclidean d, (∀ i j, dot (v i) (v j) = if i=j then 1 else 0) ∧
      ∀ i a, dot (v i) (x a)=0 := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨v,hv,hx⟩ := ih (by omega)
    let X : I ⊕ Fin n → Euclidean d := Sum.elim x v
    obtain ⟨e,he,horth⟩ := exists_unit_orthogonal X (by simpa using (show Fintype.card I+n<d by omega))
    let w : Fin (n+1) → Euclidean d := Fin.cons e v
    refine ⟨w,?_,?_⟩
    · intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simpa [w,normSq] using he
        | succ j => simpa [w,X,Ne.symm (Fin.succ_ne_zero j)] using horth (.inr j)
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa [w,X,dot_comm] using horth (.inr i)
        | succ j => simpa [w] using hv i j
    · intro i a
      cases i using Fin.cases with
      | zero => exact horth (.inl a)
      | succ i => exact hx i a

theorem dot_finite_combination {I : Type*} [Fintype I] {d : ℕ} (v : I → Euclidean d) (a : I → ℝ) (u : Euclidean d) :
    dot (fun j => ∑ i, a i*v i j) u = ∑ i, a i*dot (v i) u := by
  simp only [dot,sum_mul,mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Real Finset

theorem basis_site_injective (d : ℕ) : Function.Injective (fun i : Fin d => spike i (1:ℝ)) := by
  intro i j h
  by_contra hh
  have h' := congrFun h i
  simp [spike,hh] at h'

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real

set_option maxHeartbeats 1200000 in

private theorem block_direction {I : Type*} [Fintype I] {d n b q : ℕ} (hn : 0 < n)
    (e : Fin b × Fin q ≃ Fin d) (x : I → Euclidean d) (u : Fin n → Euclidean d)
    (hu : ∀ i j, dot (u i) (u j) = if i=j then 1 else 0)
    (hx : ∀ i a, dot (u i) (x a) = 0) (g : Fin b) :
    ∃ v : Euclidean d, normSq v = 1 ∧ (∀ a, dot v (x a)=0) ∧
      (∑ j, ∑ i : Fin q, (u j (e (g,i)))^2) ≤
        sqrt q * ∑ i : Fin q, |v (e (g,i))| := by
  classical
  let σ (s : PatternIndex q) (i : Fin d) : ℝ :=
    if (e.symm i).1=g then cubeSign (s (e.symm i).2) else 0
  have hσ (s : PatternIndex q) (w : Euclidean d) :
      dot (σ s) w = ∑ i, cubeSign (s i)*w (e (g,i)) := by
    unfold dot
    rw [← e.sum_comp (fun i => σ s i*w i), Fintype.sum_prod_type]
    simp [σ,ite_mul]
  have hσnorm (s : PatternIndex q) : normSq (σ s) = q := by
    change dot (σ s) (σ s) = _
    rw [hσ]
    simp [σ,← sq, cubeSign_sq]
  let a (s : PatternIndex q) (j : Fin n) := dot (σ s) (u j)
  have ha (j : Fin n) :
      average (fun s => (a s j)^2) = ∑ i : Fin q, (u j (e (g,i)))^2 := by
    have h := sign_sum_second_moment q 0 (fun i => u j (e (g,i)))
    change average (fun s : PatternIndex q => ((0:ℝ)+∑ i : Fin q, cubeSign (s i)*u j (e (g,i)))^2) =
      (0:ℝ)^2+normSq (fun i : Fin q => u j (e (g,i))) at h
    simp only [a]
    simp_rw [hσ]
    simpa only [zero_add,zero_pow (by decide : 2≠0),normSq,dot,sq] using h
  obtain ⟨s, hs⟩ := exists_ge_average (fun s => ∑ j, (a s j)^2)
  rw [average_sum] at hs
  simp_rw [ha] at hs
  let y (i : Fin d) := ∑ j, a s j*u j i
  have hy (j : Fin n) : dot y (u j)=a s j := by
    rw [show dot y (u j)=∑ l, a s l*dot (u l) (u j) from dot_finite_combination u _ _]
    simp [hu,mul_ite]
  have hyNorm : normSq y=∑ j, (a s j)^2 := by
    change dot y y=_
    rw [show dot y y=∑ j, a s j*dot (u j) y from dot_finite_combination u _ _]
    simp_rw [dot_comm _ y,hy,sq]
  have hydot : dot y (σ s)=normSq y := by
    rw [hyNorm,show dot y (σ s)=∑ j, a s j*dot (u j) (σ s) from dot_finite_combination u _ _]
    simp only [a,sq,dot_comm (σ s)]
  rw [← hyNorm] at hs
  by_cases hzero : normSq y = 0
  · let j : Fin n := ⟨0,hn⟩
    exact ⟨u j, by simpa [normSq] using hu j j, hx j,
      hs.trans (by rw [hzero]; positivity)⟩
  have hp := lt_of_le_of_ne (normSq_nonneg y) (Ne.symm hzero)
  let R := sqrt (normSq y)
  have hR : 0 < R := sqrt_pos.mpr hp
  have hR₂ : R^2 = normSq y := sq_sqrt hp.le
  have hRq : R ≤ sqrt q := by
    apply sqrt_le_sqrt
    have h := squaredDistance_nonneg y (σ s)
    rw [squaredDistance_eq, hydot, hσnorm] at h
    linarith
  let v := (1/R) • y
  have hv : normSq v = 1 := by rw [show normSq v=(1/R)^2*normSq y from normSq_smul _ _, ← hR₂]; field_simp
  have hsv : dot (σ s) v = R := by
    rw [dot_comm, show dot v (σ s)=1/R*dot y (σ s) from dot_smul_left _ _ _, hydot, ← hR₂]
    field_simp
  have hsum : R ≤ ∑ i : Fin q, |v (e (g,i))| := by
    rw [← hsv, hσ]
    apply sum_le_sum
    intro i _
    cases h : s i <;> simp [cubeSign,neg_le_abs,le_abs_self]
  refine ⟨v,hv,?_,?_⟩
  · intro i
    rw [show dot v (x i)=1/R*dot y (x i) from dot_smul_left _ _ _,
      show dot y (x i)=∑ j, a s j*dot (u j) (x i) from dot_finite_combination u _ _]
    simp [hx]
  · rw [← hR₂, sq] at hs
    exact hs.trans (mul_le_mul hRq hsum hR.le (sqrt_nonneg _))

theorem block_null_directions {I : Type*} [Fintype I] {d n b q : ℕ} (x : I → Euclidean d)
    (e : Fin b × Fin q ≃ Fin d) (hn : 0 < n) (h : Fintype.card I+n≤d) :
    ∃ v : Fin b → Euclidean d, (∀ g, normSq (v g)=1) ∧
      (∀ g i, dot (v g) (x i)=0) ∧
      (n:ℝ) ≤ sqrt q * ∑ g, ∑ i : Fin q, |v g (e (g,i))| := by
  classical
  obtain ⟨u,hu,hx⟩ := null_orthonormal_family x n h
  choose v hv horth hsum using block_direction hn e x u hu hx
  refine ⟨v,hv,horth,?_⟩
  have he (j : Fin n) :
      (∑ g, ∑ i : Fin q, (u j (e (g,i)))^2)=1 := by
    rw [← Fintype.sum_prod_type (fun (p : Fin b × Fin q) => (u j (e p))^2),
      e.sum_comp (fun i => (u j i)^2)]
    simpa [dot, sq] using hu j j
  have hsum' := Finset.sum_le_sum (fun g (_ : g ∈ (univ : Finset (Fin b))) => hsum g)
  rw [sum_comm, ← mul_sum] at hsum'
  simpa only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hsum'

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real

private theorem unit_power_gain {t z : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hz : 1 ≤ z) :
    (2*(1-t))^(z/2) ≤ (2:ℝ)^(z/2)*(1-t/2) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by linarith : 0≤1-t)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ 1-t by linarith)
  have h₁ : sqrt (1-t) ≤ 1-t/2 := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by linarith)).mp
    nlinarith [sq_nonneg t]
  apply le_trans _ h₁
  rw [Real.sqrt_eq_rpow]
  rcases ht₁.eq_or_lt with he | hl
  · subst t
    simp [Real.zero_rpow (by linarith : z/2≠0)]
  · exact Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)

private theorem orthogonal_query_gain {I : Type*} [Fintype I] {D k m : ℕ}
    (p : I → Euclidean D) (hp : Function.Injective p) (hunit : ∀ i, normSq (p i)=1)
    (Q : WeightedPointSet (Euclidean D)) {z ε : ℝ} (hz : 1 ≤ z) (hε : 0 ≤ ε)
    (hc : IsUnconstrainedCoreset (WeightedPointSet.ofFinset (WeightedPointSet.indexedSites p)) Q k z ε)
    (w : Euclidean D) (hw : normSq w=1) (hwP : ∀ i, dot (p i) w=0)
    (hwQ : ∀ y∈Q.support, dot y w=0)
    (C : Fin m → Euclidean D) (hm : 0<m) (hmk : m≤k)
    (hC : ∀ j, normSq (C j)=1) (hCQ : ∀ j y, y∈Q.support → dot y (C j)=0)
    (a : I → ℝ) (ha : ∀ i, 0≤a i) (hit : ∀ i, ∃ j, dot (p i) (C j)=a i) :
    ∑ i, a i ≤ 4*ε*Fintype.card I := by
  classical
  let P := WeightedPointSet.ofFinset (WeightedPointSet.indexedSites p)
  let B := (2:ℝ)^(z/2)
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  let W : Fin 1 → Euclidean D := fun _ => w
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hmin {l : ℕ} [Nonempty (Fin l)] (C' : Fin l → Euclidean D) (y : Euclidean D)
      (hn : ∀ j, normSq (C' j)=1) (hy : ∀ j, dot y (C' j)=0) :
      finiteMin (euclideanCost z C' y) = (normSq y + 1)^(z/2) := by
    have hh (i : Fin l) : euclideanCost z C' y i=(normSq y+1)^(z/2) := by
      rw [euclideanCost,euclideanDistance,← Real.rpow_div_two_eq_sqrt z (squaredDistance_nonneg _ _),
        squaredDistance_eq,hn,hy]
      ring_nf
    obtain ⟨i,hi⟩ := finiteMin_attained (euclideanCost z C' y)
    exact hi.symm.trans (hh i)
  have hQ : unconstrainedCost Q z C = unconstrainedCost Q z W := by
    apply weighted_sum_congr
    intro y hy
    exact (hmin C y hC (fun j => hCQ j y hy)).trans (hmin W y (fun _ => hw) (fun _ => hwQ y hy)).symm
  have hP : unconstrainedCost P z W = (Fintype.card I : ℝ)*B := by
    unfold unconstrainedCost ordinaryCost
    rw [WeightedPointSet.ofIndexed_sum p hp]
    have h (i : I) : finiteMin (euclideanCost z W (p i)) = B := by
      rw [hmin W _ (fun _ => hw) (fun _ => hwP i), hunit]
      norm_num [B]
    simp [h]
  have hcost (i : I) : finiteMin (euclideanCost z C (p i)) ≤ B*(1-a i/2) := by
    obtain ⟨j,hj⟩ := hit i
    have hdist : squaredDistance (p i) (C j) = 2*(1-a i) := by
      rw [squaredDistance_eq,hunit,hC,hj]; ring
    have hnonneg := squaredDistance_nonneg (p i) (C j)
    rw [hdist] at hnonneg
    apply (finiteMin_le _ j).trans
    rw [euclideanCost, euclideanDistance, ← Real.rpow_div_two_eq_sqrt z (squaredDistance_nonneg _ _), hdist]
    exact unit_power_gain (ha i) (by linarith) hz
  have hPa : unconstrainedCost P z C ≤ (Fintype.card I:ℝ)*B - B*(∑ i, a i)/2 := by
    unfold unconstrainedCost ordinaryCost
    rw [WeightedPointSet.ofIndexed_sum p hp]
    apply (Finset.sum_le_sum (fun i _ => hcost i)).trans_eq
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    simp
    ring
  have hPb : unconstrainedCost P z C ≤ (Fintype.card I:ℝ)*B := by
    have hh := Finset.sum_nonneg (fun i (_ : i∈(univ : Finset I)) => ha i)
    linarith [mul_nonneg hB.le hh]
  have hactive := hc m hm hmk C
  have hbase := hc 1 (by decide) (by omega) W
  change |unconstrainedCost Q z C - unconstrainedCost P z C| ≤ _ at hactive
  change |unconstrainedCost Q z W - unconstrainedCost P z W| ≤ ε*unconstrainedCost P z W at hbase
  rw [hP] at hbase
  apply (le_of_mul_le_mul_left (a := B)) _ hB
  nlinarith only [hPa,(abs_le.mp hbase).1,(abs_le.mp hactive).2, hQ,mul_le_mul_of_nonneg_left hPb hε]

private def inputBlock {d : ℕ} (u : Euclidean d) : Euclidean (Fintype.card (Fin d ⊕ Fin d)) :=
  toCoordinates (Sum.elim u (fun _ => 0))

private theorem inputBlock_norm {d : ℕ} (u : Euclidean d) : normSq (inputBlock u)=normSq u := by
  rw [inputBlock, normSq_toCoordinates]
  simp [normSq, dot, Fintype.sum_sum_type]

private theorem inputBlock_dot {d : ℕ} (u : Euclidean d) (y : Euclidean (Fintype.card (Fin d ⊕ Fin d))) :
    dot (inputBlock u) y = dot u (fun i => fromCoordinates (V := Fin d ⊕ Fin d) y (.inl i)) := by
  rw [inputBlock,dot_toCoordinates_left]
  simp [dot,Fintype.sum_sum_type]

private theorem inputBlock_coord {d : ℕ} (u : Euclidean d) (i : Fin d ⊕ Fin d) :
    fromCoordinates (V := Fin d ⊕ Fin d) (inputBlock u) i = Sum.elim u (fun _ => 0) i := by
  simp [fromCoordinates,inputBlock,toCoordinates]

theorem orthogonal_block_instance (b q k : ℕ) (hb : 0<b) (_hq : 0<q) (hk : 2*b≤k)
    {z ε : ℝ} (hz : 1≤z) (hε : 0≤ε) (hscale : ε*sqrt q≤1/8) :
    DistinctUnconstrainedHardInstance k z ε ((b:ℝ)*q/2) := by
  classical
  let d := b*q
  let D := Fintype.card (Fin d ⊕ Fin d)
  let e : Fin b × Fin q ≃ Fin d := finProdFinEquiv
  let p (i : Fin d) : Euclidean D := inputBlock (spike i 1)
  let P := WeightedPointSet.ofFinset (WeightedPointSet.indexedSites p)
  have hp : Function.Injective p := by
    intro i j hij
    apply basis_site_injective d
    funext l
    have hh := congrArg (fun y => fromCoordinates (V := Fin d ⊕ Fin d) y (.inl l)) hij
    simpa [p,inputBlock_coord] using hh
  have huP i : normSq (p i)=1 := by
    change normSq (inputBlock (spike i 1)) = 1
    rw [inputBlock_norm, normSq, spike_norm_sq]
    norm_num
  have hpMem (i : Fin d) : p i ∈ P.support := by
    simp only [P,WeightedPointSet.ofFinset_support,WeightedPointSet.mem_indexedSites]
    exact ⟨i,rfl⟩
  refine ⟨D,WeightedPointSet.indexedSites p,?_⟩
  intro Q hc
  by_contra! hsmall
  have hd : (d:ℝ)=(b:ℝ)*q := by simp [d]
  have hlt : Q.supportSize < d := by
    exact_mod_cast (show (Q.supportSize:ℝ)<d by rw [hd]; linarith [show (0:ℝ)<b*q by positivity])
  let x (y : Q.support) (i : Fin d) :=
    fromCoordinates (V := Fin d ⊕ Fin d) (y:Euclidean D) (.inl i)
  obtain ⟨v,hv,horth,hgain⟩ := block_null_directions x e (Nat.sub_pos_of_lt hlt)
    (n := d-Q.supportSize) (by rw [Fintype.card_coe]; change Q.supportSize + (d-Q.supportSize) ≤ d; omega)
  obtain ⟨w,hw,hwP,hwQ⟩ := exists_reserved_unit d d P Q (by
    intro pt hpt i
    change pt ∈ (WeightedPointSet.ofFinset (WeightedPointSet.indexedSites p)).support at hpt
    rw [WeightedPointSet.ofFinset_support] at hpt
    obtain ⟨j,rfl⟩ := (WeightedPointSet.mem_indexedSites p pt).mp hpt
    exact inputBlock_coord _ (.inr i)) hlt
  let a (i : Fin d) := |v (e.symm i).1 i|
  let t := Fintype.equivFin (Fin b × Bool)
  let signed (j : Fin b × Bool) : Euclidean d := if j.2 then -(v j.1) else v j.1
  let C (l : Fin (Fintype.card (Fin b × Bool))) : Euclidean D := inputBlock (signed (t.symm l))
  have hcard : Fintype.card (Fin b × Bool)=2*b := by simp [Nat.mul_comm]
  have hs := orthogonal_query_gain p hp huP Q hz hε hc w hw
    (fun i => (dot_comm _ _).trans (hwP _ (hpMem i))) (fun y hy => (dot_comm _ _).trans (hwQ y hy))
    C (by rw [hcard]; omega) (by rw [hcard]; exact hk)
    (fun l => by
      rw [show C l=inputBlock (signed (t.symm l)) from rfl,inputBlock_norm]
      unfold signed
      split <;> simp [hv,normSq_neg])
    (fun l y hy => by
      rw [dot_comm, show C l=inputBlock (signed (t.symm l)) from rfl,inputBlock_dot]
      change dot (signed (t.symm l)) (x ⟨y,hy⟩)=0
      unfold signed
      split <;> simp [dot_neg_left,horth])
    a (fun i => abs_nonneg _) (by
      intro i
      let g := (e.symm i).1
      have hcomp (l : Fin b × Bool) : dot (p i) (C (t l)) = signed l i := by
        change dot (inputBlock (spike i 1)) (inputBlock (signed (t.symm (t l)))) = _
        rw [Equiv.symm_apply_apply, inputBlock, inputBlock, dot_toCoordinates]
        simp [dot, Fintype.sum_sum_type, spike, ite_mul]
      by_cases hi : 0 ≤ v g i
      · exact ⟨t (g,false),by simpa [signed,a,g,abs_of_nonneg hi] using hcomp (g,false)⟩
      · exact ⟨t (g,true),by simpa [signed,a,g,abs_of_neg (lt_of_not_ge hi)] using hcomp (g,true)⟩)
  have hsum : (∑ g, ∑ j : Fin q, |v g (e (g,j))|) = ∑ i, a i := by
    rw [← e.sum_comp a,Fintype.sum_prod_type]
    simp [a]
  rw [hsum,Nat.cast_sub hlt.le] at hgain
  rw [Fintype.card_fin] at hs
  have h := mul_le_mul_of_nonneg_left hs (sqrt_nonneg (q:ℝ))
  nlinarith only [hgain, h, mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg (α:=ℝ) d),hsmall,hd]

theorem lemma11_5_baseline {z : ℝ} (hz : 1 ≤ z) (k : ℕ) (hk : 2 ≤ k) {ε : ℝ}
    (hε : 0<ε) (hε₁ : ε<1) :
    DistinctUnconstrainedHardInstance k z ε ((1/1024:ℝ)*baselineRate k ε) := by
  classical
  have hinv : ε^(-2:ℝ) = 1/ε^2 := by rw [Real.rpow_neg hε.le, Real.rpow_two, one_div]
  by_cases hsmall : ε ≤ 1/16
  · let b := k/2
    let q := ⌊1/(64*ε^2)⌋₊
    have hb : 0<b := by dsimp [b]; omega
    have hbk : 2*b≤k := by dsimp [b]; omega
    have hkb : k≤3*b := by dsimp [b]; omega
    have hbase : 2≤1/(64*ε^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [pow_le_pow_left₀ hε.le hsmall 2]
    have hq : 0<q := by
      have h : 2≤q := Nat.le_floor hbase
      omega
    have hlo := Nat.lt_floor_add_one (1/(64*ε^2))
    have hup : (q:ℝ)≤1/(64*ε^2) := Nat.floor_le (by positivity)
    have hql : (1/(64*ε^2))/2 ≤ (q:ℝ) := by change _ < (q:ℝ)+1 at hlo; linarith
    have hsc : ε*sqrt q ≤ 1/8 := by
      apply (sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ)≤1/8)).mp
      rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
      have h := (le_div_iff₀ (by positivity)).mp hup
      nlinarith only [h]
    obtain ⟨D,P,H⟩ := orthogonal_block_instance b q k hb hq hbk hz hε.le hsc
    refine ⟨D,P,fun Q hc => le_trans ?_ (H Q hc)⟩
    rw [baselineRate,hinv]
    have hb' : (k:ℝ) ≤ 3*b := by exact_mod_cast hkb
    have hh := mul_le_mul_of_nonneg_left hql (Nat.cast_nonneg (α:=ℝ) b)
    have hh' := mul_le_mul_of_nonneg_right hb' (show 0 ≤ 1/ε^2 by positivity)
    field_simp at hh hh' ⊢
    nlinarith only [hh,hh',Nat.cast_nonneg (α := ℝ) k]
  · obtain ⟨D,P,_,H⟩ := elementary_unconstrained_lower_bound k (by omega) z ε (by linarith) hε₁
    refine ⟨D,P,fun Q hc => le_trans (b := (k : ℝ)) ?_ (by exact_mod_cast H Q hc)⟩
    rw [baselineRate,hinv]
    have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/16:ℝ)) (le_of_not_ge hsmall) 2
    have hfac : 1/ε^2 ≤ 256 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    nlinarith only [mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg (α:=ℝ) k),Nat.cast_nonneg (α := ℝ) k]

end CapacitatedCoresets
end
end

open CapacitatedCoresets
theorem solution {z : ℝ} (hz : 1 ≤ z) (k : ℕ) (hk : 2 ≤ k) {ε : ℝ}
    (hε : 0<ε) (hε₁ : ε<1) :
    DistinctUnconstrainedHardInstance k z ε ((1/1024:ℝ)*baselineRate k ε) :=
  CapacitatedCoresets.lemma11_5_baseline hz k hk hε hε₁
