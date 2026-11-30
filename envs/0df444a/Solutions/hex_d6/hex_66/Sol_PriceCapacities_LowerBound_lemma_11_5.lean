-- Prove2me | solution 1 for PriceCapacities.LowerBound.lemma_11_5
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-28T14:39:28.730573+00:00
-- url     : https://prove2.me/submissions/1acadc81-b005-4abf-b066-8a853147aa8d

import Definitions.hex_c8.hex_93.Def_PriceCapacities_LowerBound_UnconstrainedModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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

@[simp] theorem mass_eq_sum (P : WeightedPointSet X) :
    P.mass = ∑ x ∈ P.support, P.weight x := by
  simp [mass, sum]

theorem sum_nonneg (P : WeightedPointSet X) {f : X → ℝ}
    (hf : ∀ x ∈ P.support, 0 ≤ f x) : 0 ≤ P.sum f := by
  exact Finset.sum_nonneg fun x hx => mul_nonneg (P.nonneg x) (hf x hx)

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

@[simp] theorem ofFinset_mass (s : Finset X) : (ofFinset s).mass = (s.card : ℝ) := by
  classical
  simp [mass_eq_sum, ofFinset_weight]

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

theorem toCoordinates_injective : Function.Injective (@toCoordinates I _) := by
  intro x y h
  funext i
  have hi := congrFun h ((Fintype.equivFin I) i)
  simpa [toCoordinates] using hi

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

namespace CapacitatedCoresets

def coarseRate (z : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  (k : ℝ) * min (k : ℝ) (ε ^ (-(z + 2)))

def Lemma11_5Statement : Prop :=
  ∀ z : ℝ, 1 ≤ z → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      DistinctUnconstrainedHardInstance k z ε (c * coarseRate z k ε) ∧
      DistinctUnconstrainedHardInstance k z ε (c * baselineRate k ε)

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

private theorem spike_index {m : ℕ} (i j : Fin m) {r : ℝ} (hr : r ≠ 0)
    (h : spike i r = spike j r) : i=j := by
  by_contra hne
  have hh := congrFun h i
  simp [spike,hne,Ne.symm hne,hr] at hh

theorem point_injective {H B q N : ℕ} {T R : ℝ} (hT : T ≠ 0) (hR : R ≠ 0) :
    Function.Injective (point (H:=H) (B:=B) (q:=q) (N:=N) T R) := by
  rintro ⟨h,i,j⟩ ⟨h',i',j'⟩ he
  have h0 := toCoordinates_injective he
  have ht : T*(h:ℝ) = T*(h':ℝ) := congrFun h0 (.inl ())
  have h1 : h = h' := Fin.ext (by exact_mod_cast (mul_left_cancel₀ hT ht))
  have h2 := spike_index i i' one_ne_zero (funext (fun l => congrFun h0 (.inr (.inr (.inl l)))))
  have h3 := spike_index j j' hR (funext (fun l => congrFun h0 (.inr (.inl l))))
  simp [h1,h2,h3]

def input {H B q N : ℕ} (T R : ℝ) :=
  WeightedPointSet.indexedSites (point (H:=H) (B:=B) (q:=q) (N:=N) T R)

theorem input_size {H B q N : ℕ} {T R : ℝ} (hT : T ≠ 0) (hR : R ≠ 0) :
    (input (H:=H) (B:=B) (q:=q) (N:=N) T R).card = H*q*B := by
  rw [input,WeightedPointSet.indexedSites_card _ (point_injective hT hR)]
  simp [Labels,Nat.mul_assoc]

theorem anchor_square {H B q N : ℕ} (T R : ℝ) (a : Labels H q B) (l : Fin H) (b : Fin B) :
    squaredDistance (point (N:=N) T R a) (anchor T R l b) =
      (T*(a.1:ℝ)-T*(l:ℝ))^2 + squaredDistance (spike a.2.2 R) (spike b R) + 1 := by
  rw [point,anchor,squaredDistance_toCoordinates]
  unfold squaredDistance
  simp [coords,Fintype.sum_sum_type,spike]
  ring

def anchorQuery {H B q N : ℕ} (T R : ℝ) :
    Fin (Fintype.card (Fin H × Fin B)) → Euclidean (Fintype.card (Axis B q N)) :=
  fun i => let a := (Fintype.equivFin (Fin H × Fin B)).symm i; anchor T R a.1 a.2

theorem input_shell {H B q N : ℕ} [NeZero H] [NeZero B] (T R : ℝ) (a : Labels H q B) :
    nearestDistance (anchorQuery (H:=H) T R) (point (N:=N) T R a) = 1 := by
  let e := Fintype.equivFin (Fin H × Fin B)
  have own : squaredDistance (point (N:=N) T R a) (anchor T R a.1 a.2.2) = 1 := by
    rw [anchor_square]; simp [squaredDistance]
  apply le_antisymm
  · apply (nearestDistance_le _ _ (e (a.1,a.2.2))).trans
    simpa [anchorQuery,e,euclideanDistance,own]
  · apply le_finiteMin
    intro i
    let b := e.symm i
    change 1 ≤ sqrt (squaredDistance (point (N:=N) T R a) (anchor T R b.1 b.2))
    rw [anchor_square]
    have hpos := squaredDistance_nonneg (spike a.2.2 R) (spike b.2 R)
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith [sq_nonneg (T*(a.1:ℝ)-T*(b.1:ℝ)),squaredDistance_nonneg (spike a.2.2 R) (spike b.2 R)]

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

theorem radial {z : ℝ} (hz : 1 ≤ z) (hne : z ≠ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ {H B q N k : ℕ} [NeZero H] [NeZero B] (T R ε : ℝ),
      T ≠ 0 → R ≠ 0 → H*B ≤ k →
      ∀ Q : WeightedPointSet (Euclidean (Fintype.card (Axis B q N))),
      IsUnconstrainedCoreset (WeightedPointSet.ofFinset (input (H:=H) T R)) Q k z ε →
      Q.supportSize < N →
      let ρ := nearestDistance (anchorQuery (H:=H) (B:=B) (q:=q) (N:=N) T R)
      (∑ x ∈ Q.support.filter (fun x => ρ x ∈ Set.Icc (1/2:ℝ) 2), Q.weight x*(ρ x-1)^2) ≤
        c*(ε*(H*q*B:ℕ)) ∧
      (∑ x ∈ Q.support.filter (fun x => ρ x ∉ Set.Icc (1/2:ℝ) 2), Q.weight x*(1+ρ x^z)) ≤
        c*(ε*(H*q*B:ℕ)) := by
  classical
  obtain ⟨c,hc,hr⟩ := coreset_anchor_radial hz hne
  refine ⟨c,hc,?_⟩
  intro H B q N k instH instB T R ε hT hR hk Q hcore hN ρ
  let P := WeightedPointSet.ofFinset (input (H:=H) (B:=B) (q:=q) (N:=N) T R)
  let A := anchorQuery (H:=H) (B:=B) (q:=q) (N:=N) T R
  have hm : 0 < Fintype.card (Fin H × Fin B) := Fintype.card_pos
  haveI : Nonempty (Fin (Fintype.card (Fin H × Fin B))) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨u,hu,hQu,hpoint,hanchor⟩ := reserve (H:=H) T R Q hN
  have hP (x : Euclidean (Fintype.card (Axis B q N))) (hx : x ∈ P.support) :
      nearestDistance A x = 1 ∧ dot x u = 0 := by
    change x ∈ (WeightedPointSet.ofFinset _).support at hx
    rw [WeightedPointSet.ofFinset_support] at hx
    obtain ⟨a,rfl⟩ := WeightedPointSet.mem_indexedSites _ _ |>.mp hx
    exact ⟨input_shell T R a,hpoint a⟩
  have h := hr P Q A u 1 ε zero_lt_one hu (by simpa using hk) hcore hP hQu
    (fun i => hanchor _ _)
    (Q.support.filter (fun x => ρ x ∈ Set.Icc (1/2:ℝ) 2))
    (Q.support.filter (fun x => ρ x ∉ Set.Icc (1/2:ℝ) 2))
    (filter_subset _ _) (filter_subset _ _)
    (fun x hx => by simpa [ρ,A] using (mem_filter.mp hx).2)
    (fun x hx => by
      have hnot := (mem_filter.mp hx).2
      change ρ x/1 ≤ 1/2 ∨ 2 ≤ ρ x
        /1
      simp only [div_one]
      by_contra! h
      exact hnot ⟨h.1.le,h.2.le⟩)
  have hmass : P.mass = ((H*q*B:ℕ):ℝ) := by
    simp only [P,WeightedPointSet.ofFinset_mass,input_size hT hR]
  simpa only [div_one,hmass] using h

end CapacitatedCoresets.CoarseInput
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
open Finset

theorem coarse_paired_discrepancy {I : Type*} [Fintype I] (w base : I → ℝ) (g : ℝ) :
    (∑ i, (w i - 1) * (base i - if w i < 1 then g else 0)) -
      (∑ i, (w i - 1) * (base i - if 1 < w i then g else 0)) =
      g * ∑ i, |w i - 1| := by
  rw [← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy (w i) 1 with hi | hi | hi
  · simp [hi, not_lt_of_ge hi.le, abs_of_neg (sub_neg.mpr hi)]
    ring
  · simp [hi]
  · simp [hi, not_lt_of_ge hi.le, abs_of_nonneg (sub_nonneg.mpr hi.le)]
    ring

theorem coarse_missing_mass {I : Type*} [Fintype I] (w : I → ℝ)
    (missing : Finset I) (hw : ∀ i ∈ missing, w i = 0) :
    (missing.card : ℝ) ≤ ∑ i, |w i - 1| := by
  classical
  calc
    (missing.card : ℝ) = ∑ _i ∈ missing, (1 : ℝ) := by simp
    _ = ∑ i ∈ missing, |w i - 1| := by
      apply sum_congr rfl
      intro i hi
      simp [hw i hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

theorem coarse_sparse_witness {I : Type*} [Fintype I] (w base : I → ℝ) {g : ℝ}
    (hg : 0 ≤ g) (missing : Finset I) (hw : ∀ i ∈ missing, w i = 0)
    (hs : Fintype.card I ≤ 2 * missing.card) :
    g * (Fintype.card I : ℝ) / 2 ≤
      (∑ i, (w i - 1) * (base i - if w i < 1 then g else 0)) -
      (∑ i, (w i - 1) * (base i - if 1 < w i then g else 0)) := by
  rw [coarse_paired_discrepancy, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hg
  have hc : (Fintype.card I : ℝ) ≤ 2 * (missing.card : ℝ) := by exact_mod_cast hs
  exact (show (Fintype.card I : ℝ)/2 ≤ missing.card by linarith).trans
    (coarse_missing_mass w missing hw)

theorem coarse_paired_query_change {d m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (C : Fin m → Euclidean d) (C' : Fin n → Euclidean d) (x y : Euclidean d)
    {z R : ℝ} (hz : 1 ≤ z) (hR : 0 < R)
    (hx : nearestDistance C x ≤ R) (hy : nearestDistance C y ≤ R)
    (hx' : nearestDistance C' x ≤ R) (hy' : nearestDistance C' y ≤ R) :
    |(nearestDistance C x ^ z - nearestDistance C' x ^ z) -
      (nearestDistance C y ^ z - nearestDistance C' y ^ z)| ≤
      2 * (z*R^(z-1)) * euclideanDistance x y := by
  have h {l : ℕ} [Nonempty (Fin l)] (F : Fin l → Euclidean d)
      (h₁ : nearestDistance F x ≤ R) (h₂ : nearestDistance F y ≤ R) :
      |nearestDistance F x ^ z - nearestDistance F y ^ z| ≤
        (z*R^(z-1)) * euclideanDistance x y :=
    (rpow_lipschitz_interval z hz R hR _ _ ⟨nearestDistance_nonneg F y, h₂⟩
      ⟨nearestDistance_nonneg F x, h₁⟩).trans
      (mul_le_mul_of_nonneg_left (abs_nearestDistance_sub_le F x y)
        (mul_nonneg (by linarith) (Real.rpow_nonneg hR.le _)))
  have ha := abs_le.mp (h C hx hy)
  have hb := abs_le.mp (h C' hx' hy')
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem coarse_snapping_error {I : Type*} (s : Finset I) (w r change : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) {L : ℝ} (hL : 0 ≤ L)
    (hchange : ∀ i ∈ s, |change i| ≤ L*r i) :
    |∑ i ∈ s, w i * change i| ≤
      L * Real.sqrt ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * r i^2) := by
  have hcs := Real.sum_sqrt_mul_sqrt_le s hw
    (fun i => mul_nonneg (hw i) (sq_nonneg (r i)))
  simp_rw [Real.sqrt_mul (hw _), Real.sqrt_sq (hr _), ← mul_assoc,
    Real.mul_self_sqrt (hw _)] at hcs
  rw [← Real.sqrt_mul (sum_nonneg (fun i _ => hw i))] at hcs
  calc
    _ ≤ ∑ i ∈ s, |w i * change i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, L * (w i * r i) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hw i), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hchange i hi) (hw i)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hcs hL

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

theorem coarse_radius_selection {z ε a : ℝ} (hz : 1 ≤ z) (hε : 0 < ε)
    (ha : 0 < a) (k : ℕ) (hk : 0 < k) :
    ∃ R : ℝ, 0 < R ∧ 32 * R^(z+2) ≤ k ∧ ε*R ≤ a ∧
      min (1/32 : ℝ) (a^(z+2)) * coarseRate z k ε ≤ k * R^(z+2) := by
  let p := z+2
  have hp : 0 < p := by dsimp [p]; linarith
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let x : ℝ := ((k : ℝ)/32)^p⁻¹
  let y := a/ε
  let c := min (1/32 : ℝ) (a^p)
  have hx : 0 < x := Real.rpow_pos_of_pos (by positivity) _
  have hy : 0 < y := div_pos ha hε
  have hxp : x^p = k/32 := Real.rpow_inv_rpow (by positivity) hp.ne'
  have hyp : y^p = a^p * ε^(-p) := by
    rw [Real.rpow_neg hε.le, ← div_eq_mul_inv, ← Real.div_rpow ha.le hε.le]
  have hR : (min x y)^p = min (x^p) (y^p) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow hx.le h hp.le)]
    · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow hy.le h hp.le)]
  refine ⟨min x y, lt_min hx hy, ?_, ?_, ?_⟩
  · change 32 * (min x y)^p ≤ k
    rw [hR, hxp]
    linarith [min_le_left ((k:ℝ)/32) (y^p)]
  · calc
      ε * min x y ≤ ε*y := mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le
      _ = a := by dsimp [y]; field_simp
  · let m := min (k:ℝ) (ε^(-p))
    have hm : 0 ≤ m := le_min hk'.le (Real.rpow_nonneg hε.le _)
    change c*((k:ℝ)*m) ≤ k*(min x y)^p
    rw [hR,hxp,hyp, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hk'.le
    apply le_min
    · calc
        c*m ≤ (1/32 : ℝ)*(k:ℝ) :=
          mul_le_mul (min_le_left _ _) (min_le_left _ _) hm (by norm_num)
        _ = _ := by ring
    · exact mul_le_mul (min_le_right _ _) (min_le_right _ _) hm (Real.rpow_nonneg ha.le _)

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
namespace CapacitatedCoresets.CoarseGrid
open Finset Real

abbrev Axis (B q : ℕ) := Fin B ⊕ (Fin q ⊕ Unit)

private def blocks {B q : ℕ} (a : Fin B → ℝ) (b : Fin q → ℝ) (h : ℝ) : Axis B q → ℝ :=
  Sum.elim a (Sum.elim b (fun _ => h))

private theorem dot_blocks {B q : ℕ} (a a' : Fin B → ℝ) (b b' : Fin q → ℝ) (h h' : ℝ) :
    dot (blocks a b h) (blocks a' b' h') = dot a a' + dot b b' + h*h' := by
  simp [blocks,dot,Fintype.sum_sum_type,add_assoc]

def site {B q : ℕ} (R : ℝ) (i : Fin q) (j : Fin B) : Axis B q → ℝ :=
  blocks (spike j R) (spike i 1) 0

def anchor {B q : ℕ} (R : ℝ) (j : Fin B) : Axis B q → ℝ :=
  blocks (spike j R) 0 0

def baseSquare (B : ℕ) (R s : ℝ) := 2*R^2+B*s^2+1-2*R

def reserveSquare (B : ℕ) (R s : ℝ) := R^2+B*s^2-2*R

def center {B q : ℕ} (R s : ℝ) (signs : Fin q → Fin B → Bool) :
    Option (Fin q) → Axis B q → ℝ
  | none => blocks 0 0 (sqrt (reserveSquare B R s))
  | some i => blocks (fun j => s*cubeSign (signs i j)) (spike i R) 0

private theorem sign_norm {B : ℕ} (s : ℝ) (v : Fin B → Bool) :
    dot (fun j => s*cubeSign (v j)) (fun j => s*cubeSign (v j)) = B*s^2 := by
  unfold dot
  simp_rw [← sq, mul_pow, cubeSign_sq, mul_one]
  simp

private theorem reserve_nonneg (B : ℕ) {R s : ℝ} (hR : 2 ≤ R) : 0 ≤ reserveSquare B R s := by
  unfold reserveSquare
  nlinarith [mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hR),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (sq_nonneg s)]

private theorem reserve_distance {B q : ℕ} {R s : ℝ} (hR : 2 ≤ R)
    (v : Fin q → Fin B → Bool) (b : Fin q → ℝ) (j : Fin B) :
    squaredDistance (blocks (spike j R) b 0) (center R s v none) =
      baseSquare B R s + dot b b - 1 := by
  simp only [squaredDistance_eq,normSq,center,dot_blocks,spike_norm_sq]
  simp [dot, ← sq, Real.sq_sqrt (reserve_nonneg (s:=s) B hR)]
  unfold baseSquare reserveSquare
  ring

private theorem row_distance {B q : ℕ} (R s : ℝ)
    (v : Fin q → Fin B → Bool) (b : Fin q → ℝ) (j : Fin B) (l : Fin q) :
    squaredDistance (blocks (spike j R) b 0) (center R s v (some l)) =
      baseSquare B R s + dot b b - 1 + 2*R*(1-s*cubeSign (v l j)-b l) := by
  simp only [squaredDistance_eq,normSq,center,dot_blocks,spike_norm_sq,sign_norm]
  rw [dot_comm (spike j R), dot_spike_right, dot_spike_right b]
  simp only [baseSquare]
  ring

theorem selected_site_square {B q : ℕ} {R s : ℝ} (hR : 2 ≤ R) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (v : Fin q → Fin B → Bool) (i : Fin q) (j : Fin B) :
    finiteMin (fun l => squaredDistance (site R i j) (center R s v l)) =
      baseSquare B R s - if v i j then 2*R*s else 0 := by
  have hn : squaredDistance (site R i j) (center R s v none) = baseSquare B R s := by
    rw [site,reserve_distance hR,spike_norm_sq]; ring
  have hr (l : Fin q) : squaredDistance (site R i j) (center R s v (some l)) =
      baseSquare B R s + 2*R*(1-s*cubeSign (v l j) - if l=i then 1 else 0) := by
    rw [site,row_distance,spike_norm_sq]; simp [spike]
  apply le_antisymm
  · cases hv : v i j
    · simpa [hn] using finiteMin_le (fun l => squaredDistance (site R i j) (center R s v l)) none
    · have h := finiteMin_le (fun l => squaredDistance (site R i j) (center R s v l)) (some i)
      rw [hr] at h
      simp [hv,cubeSign] at h ⊢
      linarith
  · apply le_finiteMin
    intro l
    have hRs : 0 ≤ 2*R*s := mul_nonneg (by linarith) hs
    cases l with
    | none => rw [hn]; cases v i j <;> simp <;> linarith
    | some l =>
      rw [hr]
      by_cases he : l=i
      · subst l; cases v i j <;> simp [cubeSign] <;> linarith
      · rw [if_neg he]
        have ht : 0 ≤ 2*R*(1-s*cubeSign (v l j)-0) := by
          apply mul_nonneg (by linarith)
          cases v l j <;> simp [cubeSign] <;> linarith
        cases v i j <;> simp <;> linarith

theorem selected_anchor_square {B q : ℕ} {R s : ℝ} (hR : 2 ≤ R) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (v : Fin q → Fin B → Bool) (j : Fin B) :
    finiteMin (fun l => squaredDistance (anchor R j) (center R s v l)) =
      baseSquare B R s - 1 := by
  have hn : squaredDistance (anchor R j) (center R s v none) = baseSquare B R s - 1 := by
    rw [anchor,reserve_distance hR]; simp [dot]
  apply le_antisymm ((finiteMin_le _ none).trans_eq hn)
  apply le_finiteMin
  intro l
  cases l with
  | none => rw [hn]
  | some i =>
    rw [anchor,row_distance]
    simp only [dot, Pi.zero_apply, mul_zero, sum_const_zero, add_zero, sub_zero]
    have h : 0 ≤ 2*R*(1-s*cubeSign (v i j)) := by
      apply mul_nonneg (by linarith)
      cases v i j <;> simp [cubeSign] <;> linarith
    linarith

theorem selected_site_power {B q : ℕ} {R s z : ℝ} (hR : 2 ≤ R) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hz : 0 ≤ z) (v : Fin q → Fin B → Bool) (i : Fin q) (j : Fin B) :
    finiteMin (fun l => (squaredDistance (site R i j) (center R s v l))^(z/2)) =
      (baseSquare B R s)^(z/2) - if v i j then
        (baseSquare B R s)^(z/2) - (baseSquare B R s-2*R*s)^(z/2) else 0 := by
  let ds l := squaredDistance (site R i j) (center R s v l)
  have hpow : finiteMin (fun l => ds l ^ (z/2)) = (finiteMin ds)^(z/2) := by
    obtain ⟨l,hl⟩ := finiteMin_attained ds
    apply le_antisymm ((finiteMin_le _ l).trans_eq (congrArg (fun a : ℝ => a^(z/2)) hl))
    exact le_finiteMin _ _ (fun i => Real.rpow_le_rpow
      (le_finiteMin _ _ (fun _ => squaredDistance_nonneg _ _)) (finiteMin_le _ i) (by linarith))
  change finiteMin (fun l => ds l ^ (z/2)) = _
  rw [hpow, show finiteMin ds = _ from selected_site_square hR hs hs₁ v i j]
  cases v i j <;> simp

theorem selected_gain_lower {z : ℝ} (hz : 1 ≤ z) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∀ R : ℝ, 4 ≤ R → (B:ℝ) ≤ R^2 →
      c*R^(z-1) ≤ (baseSquare B R (1/8))^(z/2) -
        (baseSquare B R (1/8)-2*R*(1/8))^(z/2) := by
  let α := z/2
  have hα : 0 < α := by dsimp [α]; linarith
  let K := min 1 ((4:ℝ)^(α-1))
  have hK : 0 < K := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨α*K/4, by positivity, fun B R hR hB => ?_⟩
  let A := baseSquare B R (1/8)
  let b := A-2*R*(1/8)
  have hR₀ : 0 < R := by linarith
  have hstep : A-b = R/4 := by dsimp [b]; ring
  have hlow : R^2 ≤ b := by
    dsimp [b,A,baseSquare]
    nlinarith [mul_nonneg hR₀.le (sub_nonneg.mpr hR),Nat.cast_nonneg (α:=ℝ) B]
  have hhigh : A ≤ (4:ℝ)*R^2 := by
    dsimp [A,baseSquare]; nlinarith [sq_nonneg R]
  have hlt : b < A := by linarith
  obtain ⟨u,hu,heq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x^α)
    (fun x => α*x^(α-1)) hlt (Real.continuous_rpow_const hα.le).continuousOn
    (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (by linarith [sq_pos_of_pos hR₀,hx.1] : x ≠ 0)))
  have hpos : 0 < u := by linarith [sq_pos_of_pos hR₀,hu.1]
  have hU : K*(R^2)^(α-1) ≤ u^(α-1) := by
    rcases le_total 0 (α-1) with h | h
    · exact (mul_le_of_le_one_left (Real.rpow_nonneg (sq_nonneg _) _) (min_le_left _ _)).trans
        (Real.rpow_le_rpow (sq_nonneg _) (hlow.trans hu.1.le) h)
    · calc
        _ ≤ (4:ℝ)^(α-1)*(R^2)^(α-1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (sq_nonneg _) _)
        _ = (4*R^2)^(α-1) := (Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg R)).symm
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hpos (hu.2.le.trans hhigh) h
  have hpow : (R^2)^(α-1)*R = R^(z-1) := by
    rw [← Real.rpow_natCast_mul hR₀.le, ← Real.rpow_add_one hR₀.ne']
    congr 1; dsimp [α]; ring
  have he := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp heq
  rw [hstep] at he
  change α*K/4*R^(z-1) ≤ A^α-b^α
  rw [← hpow]
  linarith only [he, mul_le_mul_of_nonneg_right hU (mul_nonneg hα.le hR₀.le)]

theorem snapped_copy_witness {z : ℝ} (hz : 1 ≤ z) :
    ∃ c : ℝ, 0 < c ∧ ∀ B q : ℕ, ∀ R : ℝ, 4 ≤ R → (B:ℝ) ≤ R^2 →
      ∀ w : Fin q × Fin B → ℝ, ∀ missing : Finset (Fin q × Fin B),
      (∀ a ∈ missing, w a = 0) → q*B ≤ 2*missing.card →
      ∃ pos neg : Fin q → Fin B → Bool,
        let err := fun (v : Fin q → Fin B → Bool) =>
          ∑ a : Fin q × Fin B, (w a-1)*finiteMin (fun l =>
            (squaredDistance (site R a.1 a.2) (center R (1/8) v l))^(z/2))
        c*R^(z-1)*(q*B)/2 ≤ err pos - err neg := by
  classical
  obtain ⟨c,hc,hgain⟩ := selected_gain_lower hz
  refine ⟨c,hc,fun B q R hR hB w missing hw hs => ?_⟩
  let A := (baseSquare B R (1/8))^(z/2)
  let g := A-(baseSquare B R (1/8)-2*R*(1/8))^(z/2)
  have hg : c*R^(z-1) ≤ g := hgain B R hR hB
  have hg₀ : 0 ≤ g := (mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)).trans hg
  refine ⟨fun i j => decide (w (i,j) < 1), fun i j => decide (1 < w (i,j)), ?_⟩
  dsimp only
  simp_rw [selected_site_power (by linarith : 2 ≤ R) (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num : (1:ℝ)/8 ≤ 1) (by linarith : 0 ≤ z)]
  simp only [decide_eq_true_eq, Prod.mk.eta]
  have hs' : Fintype.card (Fin q × Fin B) ≤ 2*missing.card := by simpa using hs
  have hwit := coarse_sparse_witness w (fun _ => A) hg₀ missing hw hs'
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hwit
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg (by positivity)) (by norm_num)).trans hwit

theorem center_norm_bound {B q : ℕ} {R : ℝ} (hR : 2 ≤ R) (hB : (B:ℝ) ≤ R^2)
    (v : Fin q → Fin B → Bool) (i : Option (Fin q)) :
    normSq (center R (1/8) v i) ≤ (2*R)^2 := by
  cases i with
  | none =>
    simp only [center,normSq,dot_blocks]
    have H := Real.sq_sqrt (reserve_nonneg (s:=1/8) B hR)
    simp [dot,← sq]
    dsimp only [reserveSquare] at H ⊢
    norm_num at H ⊢
    nlinarith [sq_nonneg R]
  | some i =>
    simp only [center,normSq,dot_blocks,sign_norm,spike_norm_sq]
    nlinarith [sq_nonneg R]

end CapacitatedCoresets.CoarseGrid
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

def lift {B q N : ℕ} (o : ℝ) (u : Fin N → ℝ) (x : CoarseGrid.Axis B q → ℝ) :
    Euclidean (Fintype.card (Axis B q N)) :=
  toCoordinates (coords o (fun j => x (.inl j)) (fun i => x (.inr (.inl i)))
    (x (.inr (.inr ())) • u))

theorem lift_square {B q N : ℕ} (o : ℝ) (u : Fin N → ℝ) (hu : normSq u = 1)
    (x y : CoarseGrid.Axis B q → ℝ) :
    squaredDistance (lift o u x) (lift o u y) = squaredDistance x y := by
  have hs (a b : ℝ) : (∑ i, (a*u i-b*u i)^2) = (a-b)^2 := by
    have H : (∑ i, u i^2) = 1 := by simpa [normSq,dot,← sq] using hu
    simp_rw [← sub_mul,mul_pow]; rw [← mul_sum,H,mul_one]
  rw [lift,lift,squaredDistance_toCoordinates]
  simp [squaredDistance,coords,Fintype.sum_sum_type,Pi.smul_apply,smul_eq_mul,hs]

theorem lift_site {H B q N : ℕ} (T R : ℝ) (u : Fin N → ℝ) (h : Fin H) (i : Fin q) (j : Fin B) :
    lift (T*h) u (CoarseGrid.site R i j) = point T R (h,i,j) := by
  unfold lift point
  apply congrArg toCoordinates
  funext t
  rcases t with _ | t
  · rfl
  rcases t with t | t
  · rfl
  rcases t with t | t
  · rfl
  · change (0:ℝ)*u t = 0; ring

theorem lift_anchor {H B q N : ℕ} (T R : ℝ) (u : Fin N → ℝ) (h : Fin H) (j : Fin B) :
    lift (B:=B) (q:=q) (T*h) u (CoarseGrid.anchor R j) = anchor T R h j := by
  unfold lift anchor
  apply congrArg toCoordinates
  funext t
  rcases t with _ | t
  · rfl
  rcases t with t | t
  · rfl
  rcases t with t | t
  · rfl
  · change (0:ℝ)*u t = 0; ring

abbrev GlobalLabel {H : ℕ} (h : Fin H) (B q : ℕ) :=
  ({l : Fin H // l ≠ h} × Fin B) ⊕ Option (Fin q)

def replaceCopy {H B q N : ℕ} {I : Type*} (T R : ℝ) (h : Fin H)
    (C : I → Euclidean (Fintype.card (Axis B q N))) :
    ({l : Fin H // l ≠ h} × Fin B) ⊕ I → Euclidean (Fintype.card (Axis B q N))
  | .inl (l,j) => anchor T R l.val j
  | .inr i => C i

def fullQuery {H B q N : ℕ} (T R : ℝ) (u : Fin N → ℝ) (v : Fin q → Fin B → Bool)
    (h : Fin H) : GlobalLabel h B q → Euclidean (Fintype.card (Axis B q N)) :=
  replaceCopy T R h (fun i => lift (T*h) u (CoarseGrid.center R (1/8) v i))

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

theorem lift_radius {B q N H : ℕ} (T : ℝ) (h : Fin H) (u : Fin N → ℝ) (hu : normSq u = 1)
    (y : CoarseGrid.Axis B q → ℝ) :
    euclideanDistance (origin T h) (lift (T*h) u y) = Real.sqrt (normSq y) := by
  have he : origin (B:=B) (q:=q) (N:=N) T h = lift (T*h) u 0 := by
    simp only [origin,lift,Pi.zero_apply,zero_smul]; rfl
  rw [euclideanDistance,he,lift_square _ _ hu]
  simp [squaredDistance,normSq,dot,← sq]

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

theorem active_minimum {H B q N : ℕ} (T R : ℝ) (u : Fin N → ℝ) (hu : normSq u = 1)
    (v : Fin q → Fin B → Bool) (h : Fin H) (hR : 4 ≤ R) (hB : (B:ℝ) ≤ R^2)
    (hT : 20*R ≤ T) (x : Euclidean (Fintype.card (Axis B q N)))
    (hx : euclideanDistance x (origin T h) ≤ T/10) :
    labeledDistance (fullQuery T R u v h) x =
      labeledDistance (fun i => lift (T*h) u (CoarseGrid.center R (1/8) v i)) x := by
  apply replace_active_minimum _ _ _ _ _ (by linarith) hT _ hx
  intro i
  rw [lift_radius _ _ _ hu]
  exact Real.sqrt_le_iff.mpr ⟨by linarith,CoarseGrid.center_norm_bound (by linarith) hB v i⟩

theorem inactive_minimum {H B q N : ℕ} [NeZero B] (T R : ℝ) (u : Fin N → ℝ) (hu : normSq u = 1)
    (v : Fin q → Fin B → Bool) (h l : Fin H) (hl : l ≠ h) (hR : 4 ≤ R) (hB : (B:ℝ) ≤ R^2)
    (hT : 20*R ≤ T) (x : Euclidean (Fintype.card (Axis B q N)))
    (hx : euclideanDistance x (origin T l) ≤ T/10) :
    labeledDistance (fullQuery T R u v h) x = labeledDistance (anchor (q:=q) (N:=N) T R l) x := by
  apply replace_inactive_minimum _ _ _ _ hl _ _ (by linarith) hT _ hx
  intro i
  rw [lift_radius _ _ _ hu]
  exact Real.sqrt_le_iff.mpr ⟨by linarith,CoarseGrid.center_norm_bound (by linarith) hB v i⟩

theorem point_near {H B q N : ℕ} (T R : ℝ) (a : Labels H q B) (hR : 4 ≤ R)
    (hT : 20*R ≤ T) : euclideanDistance (point (N:=N) T R a) (origin T a.1) ≤ T/10 := by
  have h := euclideanDistance_triangle (point (N:=N) T R a) (anchor T R a.1 a.2.2) (origin T a.1)
  rw [euclideanDistance_comm (anchor T R a.1 a.2.2) _,anchor_radius T R (by linarith)] at h
  have ha : euclideanDistance (point (N:=N) T R a) (anchor T R a.1 a.2.2) = 1 := by
    rw [euclideanDistance,anchor_square]; simp [squaredDistance]
  rw [ha] at h; linarith

theorem ambient_witness {z : ℝ} (hz : 1 ≤ z) :
    ∃ c : ℝ, 0 < c ∧ ∀ {H B q N : ℕ} (h : Fin H) (T R : ℝ), 4 ≤ R → (B:ℝ) ≤ R^2 →
      ∀ u : Fin N → ℝ, normSq u = 1 → ∀ w : Fin q × Fin B → ℝ, ∀ missing : Finset (Fin q × Fin B),
      (∀ a ∈ missing, w a = 0) → q*B ≤ 2*missing.card →
      ∃ pos neg : Fin q → Fin B → Bool,
        let err := fun v : Fin q → Fin B → Bool => ∑ a : Fin q × Fin B, (w a-1)*
          finiteMin (fun i : Option (Fin q) =>
            squaredDistance (point T R (h,a.1,a.2))
              (lift (T*h) u (CoarseGrid.center R (1/8) v i))^(z/2))
        c*R^(z-1)*(q*B)/2 ≤ err pos - err neg := by
  obtain ⟨c,hc,hwit⟩ := CoarseGrid.snapped_copy_witness hz
  refine ⟨c,hc,?_⟩
  intro H B q N h T R hR hB u hu w missing hw hs
  obtain ⟨v,v',hv⟩ := hwit B q R hR hB w missing hw hs
  refine ⟨v,v',?_⟩
  simpa only [← lift_site T R u, lift_square _ _ hu] using hv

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

theorem full_dummy_square {H B q N : ℕ} (T R : ℝ) (u : Fin N → ℝ)
    (hu : normSq u = 1) (v : Fin q → Fin B → Bool) (h : Fin H) (hR : 4 ≤ R)
    (hB : (B:ℝ) ≤ R^2) (hT : 20*R ≤ T) (j : Fin B) :
    labeledDistance (fullQuery T R u v h) (anchor T R h j)^2 = CoarseGrid.baseSquare B R (1/8)-1 := by
  have hnear : euclideanDistance (anchor (N:=N) (q:=q) T R h j) (origin T h) ≤ T/10 := by
    rw [euclideanDistance_comm,anchor_radius T R (by linarith)]; linarith
  rw [active_minimum T R u hu v h hR hB hT _ hnear,labeled_square,← lift_anchor T R u]
  simp_rw [lift_square _ _ hu]
  exact CoarseGrid.selected_anchor_square (by linarith) (by norm_num) (by norm_num) v j

theorem full_active_cost {H B q N : ℕ} {z : ℝ} (hz : 0 ≤ z) (T R : ℝ) (u : Fin N → ℝ)
    (hu : normSq u = 1) (v : Fin q → Fin B → Bool) (h : Fin H) (hR : 4 ≤ R)
    (hB : (B:ℝ) ≤ R^2) (hT : 20*R ≤ T) (i : Fin q) (j : Fin B) :
    labeledDistance (fullQuery T R u v h) (point T R (h,i,j))^z =
      finiteMin (fun l : Option (Fin q) => squaredDistance (point T R (h,i,j))
        (lift (T*h) u (CoarseGrid.center R (1/8) v l))^(z/2)) := by
  rw [active_minimum T R u hu v h hR hB hT _ (point_near T R (h,i,j) hR hT)]
  let x := point (N:=N) T R (h,i,j)
  let C := fun l => lift (T*h) u (CoarseGrid.center R (1/8) v l)
  let D := fun l => euclideanDistance x (C l)
  have hpow (l) : D l^z = squaredDistance x (C l)^(z/2) := by
    exact (Real.rpow_div_two_eq_sqrt z (squaredDistance_nonneg x (C l))).symm
  change (finiteMin D)^z = finiteMin (fun l => squaredDistance x (C l)^(z/2))
  simp_rw [← hpow]
  obtain ⟨l,hl⟩ := finiteMin_attained D
  have hmin : 0 ≤ finiteMin D := le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _)
  refine le_antisymm (le_finiteMin _ _ (fun l => Real.rpow_le_rpow hmin (finiteMin_le _ l) hz)) ?_
  exact (finiteMin_le _ l).trans_eq (congrArg (fun a : ℝ => a^z) hl)

theorem input_paired_cost {H B q N : ℕ} [NeZero B] {z : ℝ} (T R : ℝ)
    (u : Fin N → ℝ) (hu : normSq u = 1) (v v' : Fin q → Fin B → Bool) (h : Fin H)
    (hR : 4 ≤ R) (hB : (B:ℝ) ≤ R^2) (hT : 20*R ≤ T) :
    let D := fun x => labeledDistance (fullQuery T R u v h) x^z -
          labeledDistance (fullQuery T R u v' h) x^z
    (WeightedPointSet.ofFinset (input (H:=H) (B:=B) (q:=q) T R)).sum D =
      ∑ a : Fin q × Fin B, D (point T R (h,a)) := by
  classical
  intro D
  rw [input,WeightedPointSet.ofIndexed_sum _ (point_injective (by linarith) (by linarith)),Fintype.sum_prod_type]
  apply sum_eq_single h
  · intro l _ hl
    apply sum_eq_zero; intro a _
    have hn := point_near (N:=N) T R (l,a) hR hT
    simp only [D,inactive_minimum T R u hu v h l hl hR hB hT _ hn,
      inactive_minimum T R u hu v' h l hl hR hB hT _ hn,sub_self]
  · simp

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

theorem replace_input_cost {H B q N : ℕ} [NeZero B] {I : Type*} [Fintype I] [Nonempty I]
    (T R z : ℝ) (hz : 0 ≤ z) (h : Fin H) (C : I → Euclidean (Fintype.card (Axis B q N)))
    (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R)
    (hR : 4 ≤ R) (hT : 20*R ≤ T) (hH : R^z ≤ H) :
    (WeightedPointSet.ofFinset (input (H:=H) T R)).sum
      (fun x => labeledDistance (replaceCopy T R h C) x^z) ≤ (1+4^z)*(H*q*B:ℕ) := by
  classical
  let F := replaceCopy T R h C
  haveI : Nonempty (({l : Fin H // l ≠ h} × Fin B) ⊕ I) := ⟨.inr (Classical.choice inferInstance)⟩
  have hpt (l : Fin H) (a : Fin q × Fin B) : labeledDistance F (point T R (l,a))^z ≤
      1 + if l=h then (4*R)^z else 0 := by
    let x := point (N:=N) T R (l,a)
    have own : euclideanDistance x (anchor T R l a.2) = 1 := by
      dsimp [x]; rw [euclideanDistance,anchor_square]; simp [squaredDistance]
    have h₀ : 0 ≤ labeledDistance F x := le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _)
    by_cases hl : l=h
    · subst l
      let j : I := Classical.choice inferInstance
      have t := euclideanDistance_triangle x (anchor T R h a.2) (origin T h)
      rw [own,euclideanDistance_comm (anchor T R h a.2) (origin T h),anchor_radius T R (by linarith)] at t
      have t' := (finiteMin_le (fun i => euclideanDistance x (F i)) (Sum.inr j)).trans
        (euclideanDistance_triangle x (origin T h) (C j))
      change labeledDistance F x ≤ _ at t'
      have hh := Real.rpow_le_rpow h₀ (show labeledDistance F x ≤ 4*R by linarith [hC j]) hz
      simp only [if_true]; change labeledDistance F x^z ≤ _; linarith
    · have hh : labeledDistance F x ≤ 1 := (finiteMin_le (fun i => euclideanDistance x (F i)) (Sum.inl (⟨l,hl⟩,a.2))).trans_eq own
      simpa [hl] using Real.rpow_le_rpow h₀ hh hz
  rw [input,WeightedPointSet.ofIndexed_sum _ (point_injective (by linarith) (by linarith)),Fintype.sum_prod_type]
  apply (sum_le_sum (fun l _ => sum_le_sum (fun a _ => hpt l a))).trans
  simp [sum_add_distrib,Fintype.card_prod,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by linarith : 0 ≤ R)]
  have hh := mul_le_mul_of_nonneg_left hH (show 0 ≤ (q:ℝ)*B*(4:ℝ)^z by positivity)
  nlinarith only [hh]

theorem replace_input_difference {H B q N : ℕ} [NeZero B] {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (T R z : ℝ) (h : Fin H)
    (C : I → Euclidean (Fintype.card (Axis B q N))) (C' : J → Euclidean (Fintype.card (Axis B q N)))
    (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R)
    (hC' : ∀ i, euclideanDistance (origin T h) (C' i) ≤ 2*R)
    (hR : 4 ≤ R) (hT : 20*R ≤ T) :
    (WeightedPointSet.ofFinset (input (H:=H) T R)).sum (fun x =>
      labeledDistance (replaceCopy T R h C) x^z-labeledDistance (replaceCopy T R h C') x^z) =
      ∑ a : Fin q × Fin B, (labeledDistance C (point T R (h,a))^z-labeledDistance C' (point T R (h,a))^z) := by
  classical
  rw [input,WeightedPointSet.ofIndexed_sum _ (point_injective (by linarith) (by linarith)),Fintype.sum_prod_type]
  rw [sum_eq_single h]
  · apply sum_congr rfl; intro a _
    have hn := point_near (N:=N) T R (h,a) hR hT
    rw [replace_active_minimum T R h C hC (by linarith) hT _ hn,
      replace_active_minimum T R h C' hC' (by linarith) hT _ hn]
  · intro l _ hl
    apply sum_eq_zero; intro a _
    have hn := point_near (N:=N) T R (l,a) hR hT
    rw [replace_inactive_minimum T R h l hl C hC (by linarith) hT _ hn,
      replace_inactive_minimum T R h l hl C' hC' (by linarith) hT _ hn,sub_self]
  · simp

theorem anchor_moment {H B q N k : ℕ} [NeZero H] [NeZero B] (T R z ε : ℝ) (hz : 0 ≤ z)
    (hT : T ≠ 0) (hR : R ≠ 0) (hk : H*B ≤ k)
    (Q : WeightedPointSet (Euclidean (Fintype.card (Axis B q N))))
    (hcore : IsUnconstrainedCoreset (WeightedPointSet.ofFinset (input (H:=H) T R)) Q k z ε) :
    Q.sum (fun x => nearestDistance (anchorQuery (H:=H) T R) x^z) ≤ (1+ε)*(H*q*B:ℕ) := by
  let P := WeightedPointSet.ofFinset (input (H:=H) (B:=B) (q:=q) (N:=N) T R)
  let A := anchorQuery (H:=H) (B:=B) (q:=q) (N:=N) T R
  have hpn : P.sum (fun x => nearestDistance A x^z) = (H*q*B:ℕ) := by
    dsimp only [P]
    rw [input,WeightedPointSet.ofIndexed_sum _ (point_injective hT hR)]
    simp [A,input_shell,Labels,mul_assoc]
  have hanch := hcore (Fintype.card (Fin H × Fin B)) Fintype.card_pos (by simpa using hk) A
  rw [unconstrainedCost_eq_nearest Q z hz,unconstrainedCost_eq_nearest P z hz,hpn] at hanch
  linarith only [(abs_le.mp hanch).2]

def nearSites {H B q N : ℕ} (T : ℝ) (h : Fin H)
    (Q : WeightedPointSet (Euclidean (Fintype.card (Axis B q N)))) :=
  Q.support.filter (fun x => euclideanDistance x (origin T h) ≤ T/10)

theorem local_coreset_comparison {H B q N k : ℕ} [NeZero H] [NeZero B]
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (T R z ε : ℝ) (hz : 1 ≤ z) (hε : 0 ≤ ε) (h : Fin H) (hR : 4 ≤ R)
    (hT : 60*R ≤ T) (hH : R^z ≤ H)
    (Q : WeightedPointSet (Euclidean (Fintype.card (Axis B q N))))
    (hcore : IsUnconstrainedCoreset (WeightedPointSet.ofFinset (input (H:=H) T R)) Q k z ε)
    (C : I → Euclidean (Fintype.card (Axis B q N))) (C' : J → Euclidean (Fintype.card (Axis B q N)))
    (hk : H*B+max (Fintype.card I) (Fintype.card J) ≤ k)
    (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R)
    (hC' : ∀ i, euclideanDistance (origin T h) (C' i) ≤ 2*R) :
    let P := WeightedPointSet.ofFinset (input (H:=H) (B:=B) (q:=q) (N:=N) T R)
    let F := replaceCopy T R h C
    let F' := replaceCopy T R h C'
    let n : ℝ := (H*q*B:ℕ)
    |(∑ x ∈ nearSites T h Q, Q.weight x*(labeledDistance C x^z-labeledDistance C' x^z)) -
       P.sum (fun x => labeledDistance F x^z-labeledDistance F' x^z)| ≤
      2*ε*((1+4^z)*n)+(120*z*(2:ℝ)^(z-1)*R/T)*((1+ε)*n) := by
  classical
  intro P F F' n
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
  apply hpair.trans
  have hcost := replace_input_cost T R z (by linarith) h C hC hR (by linarith) hH
  have hcost' := replace_input_cost T R z (by linarith) h C' hC' hR (by linarith) hH
  have hQ : (∑ x ∈ Q.support \ near, Q.weight x*ρ x^z) ≤ (1+ε)*n := by
    apply le_trans (b:=Q.sum (fun x => ρ x^z))
    · apply sum_le_sum_of_subset_of_nonneg sdiff_subset
      intro x _ _; exact mul_nonneg (Q.nonneg x) (Real.rpow_nonneg (nearestDistance_nonneg A x) _)
    · exact anchor_moment T R z ε (by linarith) (by linarith) (by linarith) (by omega) Q hcore
  apply add_le_add
  · change ε*(P.sum _+P.sum _) ≤ 2*ε*((1+4^z)*n)
    have hsum' := mul_le_mul_of_nonneg_left (add_le_add hcost hcost') hε
    change ε*(P.sum _+P.sum _) ≤ ε*((1+4^z)*n+(1+4^z)*n) at hsum'
    linarith only [hsum']
  · have ht0 : 0 < T := by linarith
    have hz0 : 0 < z := by linarith
    have hr0 : 0 < R := by linarith
    exact mul_le_mul_of_nonneg_left hQ (by positivity)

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

theorem owned_coreset_comparison {k : ℕ} {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (R z ε : ℝ) (hz : 1 ≤ z) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (h : Fin H) (hR : 4 ≤ R) (hH : R^z ≤ H)
    (Q : WeightedPointSet (Ambient B q N)) (C : I → Ambient B q N) (C' : J → Ambient B q N)
    (hk : H*B+max (Fintype.card I) (Fintype.card J) ≤ k) :
    let T := 100*R/ε
    let n : ℝ := (H*q*B:ℕ)
    IsUnconstrainedCoreset (WeightedPointSet.ofFinset (input (H:=H) T R)) Q k z ε →
    (∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R) →
    (∀ i, euclideanDistance (origin T h) (C' i) ≤ 2*R) →
    |(∑ x ∈ ownedSites T R h Q, Q.weight x*(labeledDistance C x^z-labeledDistance C' x^z)) -
       ∑ a : Fin q × Fin B, (labeledDistance C (point T R (h,a))^z-labeledDistance C' (point T R (h,a))^z)| ≤
      (2*(1+4^z)+5*z*(2:ℝ)^(z-1))*ε*n := by
  classical
  intro T n hcore hC hC'
  have hRp : 0 < R := by linarith
  have hTp : 0 < T := by dsimp only [T]; positivity
  have hT : 60*R ≤ T := (le_div_iff₀ hε).mpr (by nlinarith [mul_le_mul_of_nonneg_left hε₁ hRp.le])
  let W := fun x => Q.weight x*(labeledDistance C x^z-labeledDistance C' x^z)
  let s := nearSites T h Q
  let S := ownedSites T R h Q
  have hs : s ⊆ S := by
    intro x hx
    obtain ⟨hm,hr⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,near_owner T R hRp.le (by linarith) hTp h x hr⟩
  have hp := local_coreset_comparison T R z ε hz hε.le h hR hT hH Q hcore C C' hk hC hC'
  dsimp only at hp
  rw [replace_input_difference T R z h C C' hC hC' hR (by linarith)] at hp
  have hf := owned_far_gain T R z hz hRp.le hT hTp h C C' hC hC' Q
  dsimp only at hf
  have hA := anchor_moment (q:=q) (N:=N) T R z ε (by linarith) hTp.ne' hRp.ne' (by omega) Q hcore
  let K := 120*z*(2:ℝ)^(z-1)*R/T
  have hz0 : 0 < z := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf' := hf.trans (mul_le_mul_of_nonneg_left hA hK)
  let D := ∑ a : Fin q × Fin B, (labeledDistance C (point T R (h,a))^z-labeledDistance C' (point T R (h,a))^z)
  change |(∑ x ∈ S, W x)-D| ≤ _
  rw [← sum_sdiff hs]
  rw [add_sub_assoc]
  apply (abs_add_le _ _).trans
  apply (add_le_add hf' hp).trans
  have he : K = (6/5:ℝ)*z*2^(z-1)*ε := by dsimp [K,T]; field_simp; ring
  change K*((1+ε)*n)+(2*ε*((1+4^z)*n)+K*((1+ε)*n)) ≤ _
  rw [he]
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hz' : 0 ≤ z*(2:ℝ)^(z-1)*ε*n := by positivity
  nlinarith only [hz',mul_le_mul_of_nonneg_right hε₁ hz']

end CapacitatedCoresets.CoarseInput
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

def snap (a : V → ℝ) (f : I → V → ℝ) : Option I → V → ℝ
  | none => a
  | some i => a + f i

theorem snap_square (x a : V → ℝ) (f : I → V → ℝ)
    (hf : ∀ i, normSq (f i) = 1) (ha : ∀ i, dot a (f i) = 0) (i : Option I) :
    squaredDistance x (snap a f i) ≤ squaredDistance x a + 1 - 2*rowScore x f i := by
  cases i with
  | none => simp [snap,rowScore]
  | some i =>
    simp only [snap,rowScore,squaredDistance_eq,normSq_add,dot_add_right,hf,ha]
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

theorem total_snap_square {Y : Type*} (s : Finset Y) (w : Y → ℝ) (hw : ∀ y ∈ s, 0 ≤ w y)
    (x a : Y → V → ℝ) (f : I → V → ℝ) (hf : ∀ i, normSq (f i) = 1)
    (ha : ∀ y ∈ s, ∀ i, dot (a y) (f i) = 0)
    {n massError radialError rowError : ℝ}
    (hm : ∑ y ∈ s, w y ≤ n + massError)
    (hr : ∑ y ∈ s, w y*squaredDistance (x y) (a y) ≤ n + radialError)
    (hrow : n-rowError ≤ ∑ y ∈ s, w y*rowScore (x y) f (rowChoice (x y) f)) :
    ∑ y ∈ s, w y*squaredDistance (x y) (snap (a y) f (rowChoice (x y) f)) ≤
      massError + radialError + 2*rowError := by
  calc
    _ ≤ ∑ y ∈ s, (w y*squaredDistance (x y) (a y)+w y -
        2*(w y*rowScore (x y) f (rowChoice (x y) f))) := by
      apply sum_le_sum
      intro y hy
      have h := mul_le_mul_of_nonneg_left (snap_square (x y) (a y) f hf (ha y hy) (rowChoice (x y) f)) (hw y hy)
      linarith only [h]
    _ ≤ _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]; linarith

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

theorem coarse_rate_of_radius {z a R₀ b : ℝ} (hz : 1 ≤ z) (ha : 0 < a)
    (hR₀ : 0 < R₀) (hb : 0 < b)
    (grid : ∀ k : ℕ, 2 ≤ k → ∀ ε R : ℝ, 0 < ε → ε < 1 → R₀ ≤ R →
      32*R^(z+2) ≤ k → ε*R ≤ a →
      DistinctUnconstrainedHardInstance k z ε (b*(k*R^(z+2)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
      DistinctUnconstrainedHardInstance k z ε (c*coarseRate z k ε) := by
  let d := min (1/32 : ℝ) (a^(z+2))
  let C := min b (R₀^(z+2))⁻¹
  have hd : 0 < d := lt_min (by norm_num) (Real.rpow_pos_of_pos ha _)
  have hC : 0 < C := lt_min hb (inv_pos.mpr (Real.rpow_pos_of_pos hR₀ _))
  refine ⟨C*d, mul_pos hC hd, fun k hk ε he he' => ?_⟩
  obtain ⟨R,hR,hkR,heR,hcount⟩ := coarse_radius_selection hz he ha k (by omega)
  have h : C*d*coarseRate z k ε ≤ C*(k*R^(z+2)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcount hC.le
  rcases le_or_gt R₀ R with hbig | hsmall
  · apply (grid k hk ε R he he' hbig hkR heR).mono
    exact h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  · apply distinct_hard_from_elementary k (by omega) z ε _ (by linarith) he'
    apply h.trans
    have hpow := Real.rpow_le_rpow hR.le hsmall.le (show 0 ≤ z+2 by linarith)
    calc
      _ ≤ (R₀^(z+2))⁻¹*(k*R₀^(z+2)) := mul_le_mul (min_le_right _ _)
        (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k)) (by positivity) (by positivity)
      _ = _ := by field_simp

theorem coarse_witness_precision {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ R₀ a : ℝ, 4 ≤ R₀ ∧ 0 < a ∧ ∀ R ε T : ℝ, R₀ ≤ R → 0 < ε →
      ε*R ≤ a → R/ε ≤ T →
      C*(Real.sqrt (C*(ε*R+R⁻¹+Real.sqrt ε))+ε*R+R^2/T) < c := by
  let t := min (1:ℝ) (c/(4*C))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have hct : C*t ≤ c/4 := by
    have h := (le_div_iff₀ (show 0 < 4*C by positivity)).mp (min_le_right (1:ℝ) (c/(4*C)))
    change C*min _ _ ≤ _; linarith
  let u := min t (t^2/(3*C))
  have hu : 0 < u := lt_min ht (by positivity)
  have hut : u ≤ t := min_le_left _ _
  have hu₁ : u ≤ 1 := hut.trans ht₁
  have hcu : 3*C*u ≤ t^2 := by
    have h := (le_div_iff₀ (show 0 < 3*C by positivity)).mp (min_le_right t (t^2/(3*C)))
    dsimp only [u]; linarith
  refine ⟨max 4 u⁻¹,u^2, le_max_left _ _,sq_pos_of_pos hu,?_⟩
  intro R ε T hR hε hprec hT
  have hR₁ : 1 ≤ R := by linarith [le_max_left (4:ℝ) u⁻¹]
  have hRpos : 0 < R := by linarith
  have hTpos : 0 < T := (div_pos hRpos hε).trans_le hT
  have hεR : ε ≤ ε*R := le_mul_of_one_le_right hε.le hR₁
  have hu₂ : u^2 ≤ u := by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu₁)]
  have hs : Real.sqrt ε ≤ u := (Real.sqrt_le_iff).mpr ⟨hu.le,hεR.trans hprec⟩
  have hinv : R⁻¹ ≤ u := by
    rw [← one_div,div_le_iff₀ hRpos]
    have h := (le_max_right (4:ℝ) u⁻¹).trans hR
    rw [← one_div,div_le_iff₀ hu] at h
    linarith
  have hsum : C*(ε*R+R⁻¹+Real.sqrt ε) ≤ t^2 := by
    have h := mul_le_mul_of_nonneg_left (show ε*R+R⁻¹+Real.sqrt ε ≤ 3*u by linarith) hC.le
    linarith
  have hs' := (Real.sqrt_le_iff).mpr ⟨ht.le,hsum⟩
  have hf : R^2/T ≤ ε*R := by
    apply (div_le_iff₀ hTpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hT) hRpos.le]
  have h := mul_le_mul_of_nonneg_left (show Real.sqrt (C*(ε*R+R⁻¹+Real.sqrt ε))+ε*R+R^2/T ≤ 3*t
    by linarith) hC.le
  linarith

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Real Set

theorem coarse_row_linearization (α : ℝ) (hα : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ A L h : ℝ, A ∈ Icc (1:ℝ) 4 →
      1 ≤ L-h → L ≤ 4 → 0 ≤ h →
      |(L^α-(L-h)^α)-α*A^(α-1)*h| ≤ K*h*(|L-A|+h) := by
  obtain ⟨K,hK,hpow⟩ := cell_power_lipschitz (α-1)
  refine ⟨α*K,mul_pos hα hK,fun A L h hA hlo hhi hh => ?_⟩
  rcases hh.eq_or_lt with he | hh'
  · simp [← he]
  have hlt : L-h < L := by linarith
  obtain ⟨u,hu,hm⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x^α)
    (fun x => α*x^(α-1)) hlt (Real.continuous_rpow_const hα.le).continuousOn
    (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1] : x ≠ 0)))
  have hd := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hm
  rw [show L-(L-h)=h by ring] at hd
  have hp := hpow u ⟨by linarith [hu.1],by linarith [hu.2]⟩
    A ⟨by linarith [hA.1],by linarith [hA.2]⟩
  have huA : |u-A| ≤ |L-A|+h := by
    have h := abs_add_le (u-L) (L-A)
    rw [sub_add_sub_cancel,abs_of_nonpos (by linarith [hu.2] : u-L ≤ 0)] at h
    linarith [hu.1]
  have hb := hp.trans (mul_le_mul_of_nonneg_left huA hK.le)
  rw [← hd, show α*u^(α-1)*h-α*A^(α-1)*h = (α*h)*(u^(α-1)-A^(α-1)) by ring,
    abs_mul,abs_of_nonneg (mul_nonneg hα.le hh)]
  linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hα.le hh)]

theorem coarse_physical_gain {z : ℝ} (hz : 1 ≤ z) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R A L a : ℝ, 0 < R → 0 ≤ a → a ≤ 2 →
      R^2 ≤ A → A ≤ 4*R^2 → R^2 ≤ L-2*R*a → L ≤ 4*R^2 →
      |L-A| ≤ D*R →
      |L^(z/2)-(L-2*R*a)^(z/2)-(2*(z/2)*R*A^(z/2-1))*a| ≤ C*R^(z-2) := by
  let α := z/2
  obtain ⟨K,hK,hlin⟩ := coarse_row_linearization α (by dsimp [α]; linarith)
  refine ⟨4*K*(D+4), by positivity, ?_⟩
  intro R A L a hR ha ha₂ hA hA' hL hL' hdiff
  let r := R^2
  have hr : 0 < r := sq_pos_of_pos hR
  let h := 2*R*a/r
  have hh : 0 ≤ h := div_nonneg (by positivity) hr.le
  have heq : L/r-h = (L-2*R*a)/r := (sub_div L _ r).symm
  have hbound := hlin (A/r) (L/r) h
    ⟨(le_div_iff₀ hr).mpr (by simpa using hA),(div_le_iff₀ hr).mpr hA'⟩
    (by rw [heq,le_div_iff₀ hr]; simpa using hL) ((div_le_iff₀ hr).mpr hL') hh
  rw [heq, ← sub_div,abs_div, abs_of_pos hr] at hbound
  have hlin' := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hr.le α)
  rw [← abs_of_nonneg (Real.rpow_nonneg hr.le α), ← abs_mul] at hlin'
  have hA₀ : 0 < A := hr.trans_le hA
  have hL₀ : 0 ≤ L := by linarith [mul_nonneg (show 0 ≤ 2*R by linarith) ha]
  have hL₂ : 0 ≤ L-2*R*a := hr.le.trans hL
  have hrescale (x : ℝ) (hx : 0 ≤ x) : r^α*(x/r)^α = x^α := by
    rw [Real.div_rpow hx hr.le]; field_simp [(Real.rpow_pos_of_pos hr α).ne']
  have hmain : r^α*(α*(A/r)^(α-1)*(2*R*a/r)) = (2*α*R*A^(α-1))*a := by
    rw [Real.div_rpow hA₀.le hr.le, Real.rpow_sub_one hr.ne']
    field_simp [(Real.rpow_pos_of_pos hr α).ne',hr.ne']
  dsimp only [h] at hlin'
  simp only [mul_sub] at hlin'
  rw [hrescale _ hL₀,hrescale _ hL₂,hmain] at hlin'
  rw [abs_of_nonneg (Real.rpow_nonneg hr.le α)] at hlin'
  refine hlin'.trans ?_
  have he : 2*R*a/r ≤ 4/R := by
    dsimp [r]; rw [div_le_div_iff₀ (sq_pos_of_pos hR) hR]
    nlinarith only [mul_le_mul_of_nonneg_left ha₂ (sq_nonneg R)]
  have he' : |L-A|/r ≤ D/R := by
    dsimp [r]; rw [div_le_div_iff₀ (sq_pos_of_pos hR) hR]
    nlinarith only [mul_le_mul_of_nonneg_right hdiff hR.le]
  have hscale : r^α/R^2 = R^(z-2) := by
    rw [Real.rpow_sub hR,Real.rpow_two]; congr 1
    dsimp only [r,α]; rw [← Real.rpow_natCast_mul hR.le]
    congr 1; push_cast; ring
  calc
    _ ≤ r^α*(K*(4/R)*(D/R+4/R)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left he hK.le) (add_le_add he' he)
          (add_nonneg (div_nonneg (abs_nonneg _) hr.le) hh) (by positivity))
        (Real.rpow_nonneg hr.le _)
    _ = 4*K*(D+4)*R^(z-2) := by rw [← hscale]; ring

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseGrid
open Finset Real

theorem good_row_gain {z : ℝ} (hz : 1 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V I : Type*} [Fintype V] [Fintype I],
      ∀ R : ℝ, 12 ≤ R → ∀ a v u : V → ℝ, ∀ f : I → V → ℝ,
      normSq a = R^2 → normSq v ≤ 4 → normSq u = 1 → dot (a+v) u = 0 →
      (∀ i, normSq (f i) = 1) → (∀ i, dot a (f i) = 0) →
      let x := a+v
      let A := 2*R^2+1
      let score := rowScore x f (rowChoice x f)
      let D := squaredDistance x (R • u)^(z/2) -
        (finiteMin (fun i : Option I => squaredDistance x (R • i.elim u f)))^(z/2)
      |D - (2*(z/2)*R*A^(z/2-1))*score| ≤ C*R^(z-2) := by
  obtain ⟨C,hC,hphys⟩ := coarse_physical_gain hz 6 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro V I _ _ R hR a v u f ha hv hu hu' hf haf x A score D
  have hR₀ : 0 < R := by linarith
  have hav := measurement_dot_bound a v hR₀.le (by norm_num : (0:ℝ) ≤ 2) ha.le (by norm_num; exact hv)
  have hscore₀ : 0 ≤ score := rowChoice_max x f none
  have hscore : score ≤ 2 := by
    dsimp only [score]
    cases hi : rowChoice x f with
    | none => norm_num [rowScore]
    | some i =>
      have h := measurement_dot_bound v (f i) (by norm_num : (0:ℝ) ≤ 2) zero_le_one
        (by norm_num; exact hv) (by simpa [hf])
      dsimp only [x,rowScore]; rw [dot_add_left,haf,zero_add]
      linarith [(abs_le.mp h).2]
  let L := normSq x+R^2
  have hL : L = 2*R^2+normSq v+2*dot a v := by
    dsimp [L,x]; rw [normSq_add,ha]; ring
  have hR₂ : 12*R ≤ R^2 := by nlinarith [mul_nonneg hR₀.le (sub_nonneg.mpr hR)]
  have hdA : |L-A| ≤ 6*R := by
    rw [hL]; dsimp [A]; apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hav).1,(abs_le.mp hav).2,normSq_nonneg v]
  have hlow : R^2 ≤ L-2*R*score := by
    rw [hL]; nlinarith only [hR₂,(abs_le.mp hav).1,normSq_nonneg v,
      mul_le_mul_of_nonneg_left hscore hR₀.le,hR₀.le]
  have hhigh : L ≤ 4*R^2 := by rw [hL]; nlinarith only [hR₂,(abs_le.mp hav).2,hv,hR]
  have hbase : squaredDistance x (R • u) = L := by
    rw [squaredDistance_eq,normSq_smul,dot_smul_right,hu,hu']; dsimp [L]; ring
  have hmin := row_comparison x u f hR₀.le hu hu' hf
  dsimp only [D]; rw [hbase,hmin]
  exact hphys R A L score hR₀ hscore₀ hscore (by dsimp [A]; nlinarith [sq_nonneg R])
    (by dsimp [A]; nlinarith only [hR,hR₂]) hlow hhigh hdA

theorem sum_row_capture {Y : Type*} (g b : Finset Y) (w score gain : Y → ℝ)
    (hw : ∀ y ∈ g, 0 ≤ w y) {n c D D₀ e M F Bad : ℝ} (hc : 0 < c)
    (hG : |D₀-c| ≤ D) (hn : 0 ≤ n)
    (hlocal : ∀ y ∈ g, |gain y - c*score y| ≤ D)
    (hm : ∑ y ∈ g, w y ≤ M) (hbad : ∑ y ∈ b, w y*gain y ≤ Bad)
    (hpaired : n*D₀ ≤ (∑ y ∈ g, w y*gain y)+(∑ y ∈ b, w y*gain y)+F+e)
    (hD : 0 ≤ D) :
    n - ((n+M)*D+Bad+F+e)/c ≤ ∑ y ∈ g, w y*score y := by
  have hup : ∑ y ∈ g, w y*gain y ≤ c*(∑ y ∈ g, w y*score y) + D*∑ y ∈ g, w y := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    have h := mul_le_mul_of_nonneg_left ((abs_le.mp (hlocal y hy)).2) (hw y hy)
    linarith only [h]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hG).1 hn
  have h₂ := mul_le_mul_of_nonneg_left hm hD
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hc]
  linarith only [h₁,h₂,hup,hbad,hpaired]

end CapacitatedCoresets.CoarseGrid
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

theorem row_anchor (T R : ℝ) (h : Fin H) (j : Fin B) (i : Fin q) :
    dot (anchor (N:=N) T R h j) (rowVector i) = 0 := by
  rw [anchor,rowVector,dot_toCoordinates]
  simp [coords,Fintype.sum_sum_type,dot]

theorem row_point (T R : ℝ) (a : Labels H q B) (i : Fin q) :
    dot (point (N:=N) T R a) (rowVector i) = if a.2.1=i then 1 else 0 := by
  classical
  rw [point,rowVector,dot_toCoordinates]
  simp [coords,Fintype.sum_sum_type,dot,spike,eq_comm]

theorem row_origin (T : ℝ) (h : Fin H) (i : Fin q) :
    dot (origin (B:=B) (N:=N) T h) (rowVector i) = 0 := by
  rw [origin,rowVector,dot_toCoordinates]
  simp [coords,Fintype.sum_sum_type,dot]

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

theorem row_radius (T R : ℝ) (hR : 0 ≤ R) (h : Fin H) (u : Fin N → ℝ) (hu : normSq u=1)
    (i : Option (Fin q)) : euclideanDistance (origin T h) (rowCenters (B:=B) T R h u i) = R := by
  rw [euclideanDistance,rowCenters,squared_translate,sub_self,squaredDistance_eq_normSq_sub,
    zero_sub,normSq_neg,normSq_smul]
  have hunit : normSq (i.elim (reserveVector (B:=B) u) rowVector) = 1 := by
    cases i with
    | none => exact reserve_unit _ hu
    | some j => exact row_unit j
  rw [hunit,mul_one,Real.sqrt_sq hR]

def baseCenters (T R : ℝ) (h : Fin H) (u : Fin N → ℝ) (_ : Unit) :
    Euclidean (Fintype.card (Axis B q N)) := rowCenters T R h u none

def score (x : Euclidean (Fintype.card (Axis B q N))) : ℝ :=
  CoarseGrid.rowScore x rowVector (CoarseGrid.rowChoice x rowVector)

theorem row_score_translate (T : ℝ) (h : Fin H) (x : Euclidean (Fintype.card (Axis B q N)))
    (i : Option (Fin q)) : CoarseGrid.rowScore (x-origin T h) rowVector i =
      CoarseGrid.rowScore x rowVector i := by
  cases i with
  | none => rfl
  | some j =>
    change dot (x-origin T h) (rowVector j) = dot x (rowVector j)
    rw [dot_comm,dot_sub_right,dot_comm _ x,dot_comm _ (origin T h),row_origin,sub_zero]

theorem score_translate (T : ℝ) (h : Fin H) (x : Euclidean (Fintype.card (Axis B q N))) :
    score (x-origin T h) = score x := by
  unfold score
  rw [row_score_translate]
  apply le_antisymm (CoarseGrid.rowChoice_max _ _ _)
  have hm := CoarseGrid.rowChoice_max (x-origin T h) rowVector (CoarseGrid.rowChoice x rowVector)
  simpa only [row_score_translate] using hm

theorem anchor_add_row (T R : ℝ) (h : Fin H) (j : Fin B) (i : Fin q) :
    anchor (N:=N) T R h j+rowVector i=point T R (h,i,j) := by
  funext v
  change coords (T*h) (spike j R) 0 (0 : Fin N → ℝ) ((Fintype.equivFin (Axis B q N)).symm v) +
    coords 0 0 (spike i 1) (0 : Fin N → ℝ) ((Fintype.equivFin (Axis B q N)).symm v) =
    coords (T*h) (spike j R) (spike i 1) (0 : Fin N → ℝ) ((Fintype.equivFin (Axis B q N)).symm v)
  rcases (Fintype.equivFin (Axis B q N)).symm v with v | v
  · simp [coords]
  rcases v with v | v
  · simp [coords]
  rcases v with v | v <;> simp [coords]

theorem point_score (T R : ℝ) (a : Labels H q B) :
    score (point (N:=N) T R a-origin T a.1)=1 := by
  let x := point (N:=N) T R a-origin T a.1
  let i := CoarseGrid.rowChoice x rowVector
  have h := CoarseGrid.rowChoice_max x rowVector (some a.2.1)
  change CoarseGrid.rowScore x rowVector (some a.2.1) ≤ CoarseGrid.rowScore x rowVector i at h
  change CoarseGrid.rowScore x rowVector i = 1
  dsimp only [x] at h ⊢
  rw [row_score_translate,row_score_translate] at h
  rw [row_score_translate]
  change dot (point (N:=N) T R a) (rowVector a.2.1) ≤ _ at h
  rw [row_point,if_pos rfl] at h
  apply le_antisymm _ h
  cases i with
  | none => norm_num [CoarseGrid.rowScore]
  | some j => change dot _ _ ≤ _; rw [row_point]; split <;> norm_num

theorem point_origin_square (T R : ℝ) (a : Labels H q B) :
    normSq (point (N:=N) T R a-origin T a.1) = R^2+1 := by
  rw [← squaredDistance_eq_normSq_sub,point,origin,squaredDistance_toCoordinates]
  simp [squaredDistance,coords,Fintype.sum_sum_type,spike]

theorem point_reserve (T R : ℝ) (a : Labels H q B) (u : Fin N → ℝ) :
    dot (point T R a) (reserveVector u)=0 := by
  rw [point,reserveVector,dot_toCoordinates]; simp [coords,dot,Fintype.sum_sum_type]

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

def inputGain (R z : ℝ) := (2*R^2+1)^(z/2)-(2*R^2+1-2*R)^(z/2)

def rowGain {B q N H : ℕ} (T R z : ℝ) (h : Fin H) (u : Fin N → ℝ) (x : Ambient B q N) :=
  labeledDistance (baseCenters T R h u) x^z-labeledDistance (rowCenters T R h u) x^z

theorem input_gain {B q N H : ℕ} (T R z : ℝ) (hR : 0 ≤ R) (h : Fin H) (u : Fin N → ℝ)
    (hu : normSq u=1) (a : Fin q × Fin B) :
    rowGain T R z h u (point T R (h,a)) = inputGain R z := by
  unfold rowGain inputGain
  rw [row_gain T R z hR h u hu _ (point_reserve _ _ _ _)]
  rw [point_score,point_origin_square,mul_one]
  ring_nf

theorem aggregate_row_gain {B q N H k : ℕ} [NeZero H] [NeZero B] (R z ε : ℝ)
    (hz : 1 ≤ z) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR : 4 ≤ R) (hH : R^z ≤ H)
    (Q : WeightedPointSet (Ambient B q N)) (u : Fin N → ℝ) (hu : normSq u=1)
    (hk : H*B+q+1 ≤ k) :
    let T := 100*R/ε
    let n : ℝ := (H*q*B:ℕ)
    IsUnconstrainedCoreset (WeightedPointSet.ofFinset (input (H:=H) T R)) Q k z ε →
    n*inputGain R z ≤ Q.sum (fun x => rowGain T R z (owner (H:=H) T R x).1 u x) +
      (H:ℝ)*((2*(1+4^z)+5*z*2^(z-1))*ε*n) := by
  classical
  intro T n hcore
  let E := (2*(1+4^z)+5*z*2^(z-1))*ε*n
  let G := fun x : Ambient B q N => rowGain T R z (owner (H:=H) T R x).1 u x
  have hs (h : Fin H) : (q:ℝ)*B*inputGain R z ≤ (∑ x ∈ ownedSites T R h Q, Q.weight x*G x)+E := by
    have hp := owned_coreset_comparison R z ε hz hε hε₁ h hR hH Q
      (baseCenters (B:=B) (q:=q) T R h u) (rowCenters T R h u)
      (by simpa [Nat.add_assoc] using hk) hcore
      (fun _ => by change euclideanDistance _ (rowCenters T R h u none) ≤ _; rw [row_radius _ _ (by linarith) _ _ hu]; linarith)
      (fun i => by rw [row_radius _ _ (by linarith) _ _ hu]; linarith)
    change |(∑ x ∈ ownedSites T R h Q, Q.weight x*rowGain T R z h u x)-
      (∑ a : Fin q × Fin B, rowGain T R z h u (point T R (h,a)))| ≤ E at hp
    simp only [input_gain T R z (by linarith) h u hu,sum_const,card_univ,Fintype.card_prod,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at hp
    have he : (∑ x ∈ ownedSites T R h Q, Q.weight x*G x) =
        ∑ x ∈ ownedSites T R h Q, Q.weight x*rowGain T R z h u x := by
      apply sum_congr rfl
      intro x hx
      dsimp only [G]
      rw [(mem_filter.mp hx).2]
    rw [he]; linarith only [(abs_le.mp hp).1]
  have htot := sum_le_sum (fun h (_ : h ∈ univ) => hs h)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib] at htot
  have hf := sum_fiberwise Q.support (fun x => (owner (H:=H) T R x).1) (fun x => Q.weight x*G x)
  change (∑ h, ∑ x ∈ ownedSites T R h Q, Q.weight x*G x) = _ at hf
  rw [hf] at htot
  rw [show n*inputGain R z = (H:ℝ)*((q:ℝ)*B*inputGain R z) by dsimp [n]; push_cast; ring]
  exact htot

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Real Finset

variable {B q N H : ℕ} [NeZero H] [NeZero B]

def snapSite (T R : ℝ) (x : Ambient B q N) : Ambient B q N :=
  let a := owner (H:=H) T R x
  CoarseGrid.snap (anchor T R a.1 a.2) rowVector (CoarseGrid.rowChoice x rowVector)

theorem snap_cell (T R : ℝ) (h : Fin H) (x : Ambient B q N) (hx : (owner T R x).1=h) :
    snapSite (H:=H) T R x = (CoarseGrid.rowChoice x rowVector).elim
      (anchor T R h (owner (H:=H) T R x).2) (fun i => point T R (h,i,(owner (H:=H) T R x).2)) := by
  dsimp only [snapSite]
  rw [hx]
  cases CoarseGrid.rowChoice x rowVector with
  | none => rfl
  | some i => exact anchor_add_row T R h _ i

theorem mass_estimate {k : ℕ} (T R z ε : ℝ) (hz : 0 ≤ z) (hT : T ≠ 0) (hR : R ≠ 0)
    (Q : WeightedPointSet (Ambient B q N)) (u : Fin N → ℝ) (hu : normSq u=1) (hk : 1 ≤ k)
    (hc : IsUnconstrainedCoreset (WeightedPointSet.ofFinset (input (H:=H) T R)) Q k z ε) :
    Q.mass ≤ (1+ε)*(H*q*B:ℕ) := by
  have hm := (abs_le.mp (unconstrained_mass_error _ Q (reserveVector u) (reserve_unit u hu) hk hz hc)).2
  rw [WeightedPointSet.ofFinset_mass,input_size hT hR] at hm
  linarith

theorem quadratic_movement {k : ℕ} (R ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hR : 4 ≤ R) (hH : R^2 ≤ H) (hH' : (H:ℝ) ≤ 2*R^2)
    (Q : WeightedPointSet (Ambient B q N)) (u : Fin N → ℝ) (hu : normSq u=1)
    (hQu : ∀ x ∈ Q.support, dot x (reserveVector u)=0) (hk : H*B+q+1 ≤ k) :
    let T := 100*R/ε
    let n : ℝ := (H*q*B:ℕ)
    IsUnconstrainedCoreset (WeightedPointSet.ofFinset (input (H:=H) T R)) Q k 2 ε →
    Q.sum (fun x => squaredDistance x (snapSite (H:=H) T R x)) ≤ 110*ε*R*n := by
  intro T n hc
  have hRp : 0 < R := by linarith
  have hTp : 0 < T := by dsimp only [T]; positivity
  have hm := mass_estimate T R 2 ε (by norm_num) hTp.ne' hRp.ne' Q u hu (by omega) hc
  have ha := anchor_moment T R 2 ε (by norm_num) hTp.ne' hRp.ne' (by omega) Q hc
  let A := fun x : Ambient B q N => anchor (q:=q) (N:=N) T R (owner (H:=H) T R x).1 (owner (H:=H) T R x).2
  have hdist (x : Ambient B q N) : squaredDistance x (A x) = nearestDistance (anchorQuery (H:=H) T R) x^(2:ℝ) := by
    rw [Real.rpow_two,← owner_distance,euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _)]
  have hs := aggregate_row_gain R 2 ε (by norm_num) hε hε₁ hR (by rwa [Real.rpow_two]) Q u hu hk hc
  have hG (x) (hx : x ∈ Q.support) : rowGain T R 2 (owner (H:=H) T R x).1 u x=2*R*score x := by
    rw [rowGain,row_gain T R 2 hRp.le _ u hu x (hQu x hx)]
    rw [score_translate]; norm_num <;> ring
  have hg : Q.sum (fun x => rowGain T R 2 (owner (H:=H) T R x).1 u x) = 2*R*Q.sum score := by
    unfold WeightedPointSet.sum; rw [mul_sum]; apply sum_congr rfl
    intro x hx; dsimp only; rw [hG x hx]; ring
  have hi : inputGain R 2=2*R := by norm_num [inputGain] <;> ring
  rw [hg,hi] at hs
  rw [show 2*(1+(4:ℝ)^(2:ℝ))+5*2*(2:ℝ)^((2:ℝ)-1)=54 by norm_num] at hs
  change n*(2*R) ≤ 2*R*Q.sum score+(H:ℝ)*(54*ε*n) at hs
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hrow : n-54*ε*R*n ≤ Q.sum score := by
    have hh := mul_le_mul_of_nonneg_right hH' (show 0 ≤ 54*ε*n by positivity)
    apply le_of_mul_le_mul_left (a:=2*R) _ (by positivity)
    linarith only [hs,hh]
  have hsm : ∑ x ∈ Q.support, Q.weight x ≤ n+ε*n := by
    simpa [n,WeightedPointSet.mass,WeightedPointSet.sum,add_mul] using hm
  have hsr : ∑ x ∈ Q.support, Q.weight x*squaredDistance x (A x) ≤ n+ε*n := by
    simp_rw [hdist]
    simpa [n,WeightedPointSet.sum,add_mul] using ha
  have h := CoarseGrid.total_snap_square Q.support Q.weight (fun x _ => Q.nonneg x)
    id A rowVector row_unit (fun x _ i => row_anchor T R _ _ i) hsm hsr hrow
  change Q.sum (fun x => squaredDistance x (snapSite (H:=H) T R x)) ≤ _ at h
  have hh := mul_le_mul_of_nonneg_right (show 1 ≤ R by linarith) (mul_nonneg hε.le hn)
  linarith only [h,hh]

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

theorem quadratic_sparse_copy {B q N H k : ℕ} [NeZero B] [NeZero q] [NeZero H]
    (R ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR : 4 ≤ R) (hH : R^2 ≤ H) (hH' : (H:ℝ) ≤ 2*R^2)
    (Q : WeightedPointSet (Ambient B q N)) (u : Fin N → ℝ) (hu : normSq u=1)
    (hQu : ∀ x ∈ Q.support, dot x (reserveVector u)=0) (hk : H*B+q+1 ≤ k)
    (hs : (Q.supportSize:ℝ) < (H*q*B:ℕ)/16) :
    let T := 100*R/ε
    IsUnconstrainedCoreset (WeightedPointSet.ofFinset (input (H:=H) T R)) Q k 2 ε →
    ∃ h : Fin H, let t := ownedSites T R h Q
      2*t.card ≤ q*B ∧ (∑ x ∈ t, Q.weight x*euclideanDistance x (snapSite (H:=H) T R x)) ≤
        60*sqrt (ε*R)*((q:ℝ)*B) := by
  classical
  intro T hc
  let n : ℝ := (H*q*B:ℕ)
  let M := (q:ℝ)*B
  let δ := ε*R
  have hRp : 0 < R := by linarith
  have hδ : 0 < δ := mul_pos hε hRp
  have hM : 0 < M := by exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B))
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have he : n=(H:ℝ)*M := by dsimp [n,M]; push_cast; ring
  let r := fun x : Ambient B q N => euclideanDistance x (snapSite (H:=H) T R x)
  have hrad (x) : 0 ≤ r x := euclideanDistance_nonneg _ _
  have hmass := mass_estimate T R 2 ε (by norm_num) (by dsimp only [T]; positivity) hRp.ne' Q u hu (by omega) hc
  have hmovement := quadratic_movement R ε hε hε₁ hR hH hH' Q u hu hQu hk hc
  have h₁ : ∑ x ∈ Q.support, Q.weight x ≤ 2*n := by
    change Q.mass ≤ _ at hmass
    simp only [WeightedPointSet.mass,WeightedPointSet.sum,mul_one] at hmass
    change _ ≤ (1+ε)*n at hmass
    linarith only [hmass,mul_le_mul_of_nonneg_right hε₁ hn]
  have h₂ : ∑ x ∈ Q.support, Q.weight x*r x^2 ≤ 110*δ*n := by
    simpa only [r,n,T,euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _),δ,mul_assoc,
      WeightedPointSet.sum] using hmovement
  have hmov := coarse_snapping_error Q.support Q.weight r r Q.nonneg hrad zero_le_one
    (fun x _ => by rw [abs_of_nonneg (hrad x),one_mul])
  rw [one_mul,abs_of_nonneg (sum_nonneg (fun x _ => mul_nonneg (Q.nonneg x) (hrad x)))] at hmov
  have hb : sqrt ((∑ x ∈ Q.support, Q.weight x)*∑ x ∈ Q.support, Q.weight x*r x^2) ≤ 15*sqrt δ*n := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h := mul_le_mul h₁ h₂ (sum_nonneg (fun x _ => mul_nonneg (Q.nonneg x) (sq_nonneg _))) (by positivity)
    nlinarith only [h, Real.sq_sqrt hδ.le,
      mul_nonneg hδ.le (sq_nonneg n),show (15*sqrt δ*n)^2=225*δ*n^2 by ring_nf; rw [Real.sq_sqrt hδ.le]; ring]
  obtain ⟨h,ht,hm,_⟩ := choose_copy Q.support (fun x => (owner (H:=H) T R x).1)
    (fun x => Q.weight x*r x) (fun _ => 0) (fun x => mul_nonneg (Q.nonneg x) (hrad x)) (fun _ => le_rfl)
    hM (show 0 < 15*sqrt δ*M by positivity) zero_lt_one
    (by rw [← he]; exact hs.le)
    (by have hh := hmov.trans hb; rw [he] at hh; linarith only [hh]) (by simp)
  refine ⟨h,?_,?_⟩
  · change (((ownedSites T R h Q).card):ℝ) ≤ M/2 at ht
    change 2*(ownedSites T R h Q).card ≤ q*B
    exact_mod_cast (show (2:ℝ)*(ownedSites T R h Q).card ≤ (q:ℝ)*B by dsimp only [M] at ht; linarith)
  · change (∑ x ∈ ownedSites T R h Q, Q.weight x*r x) ≤ 60*sqrt δ*M
    change (∑ x ∈ ownedSites T R h Q, Q.weight x*r x) ≤ 4*(15*sqrt δ*M) at hm
    linarith only [hm]

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Real Finset

def rowCoefficient (R z : ℝ) := 2*(z/2)*R*(2*R^2+1)^(z/2-1)

theorem row_coefficient_lower {z : ℝ} (hz : 1 ≤ z) :
    ∃ a : ℝ, 0 < a ∧ ∀ R : ℝ, 1 ≤ R → a*R^(z-1) ≤ rowCoefficient R z := by
  let p := z/2-1
  let a := min (1:ℝ) (3^p)
  have ha : 0 < a := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  have hz₀ : 0 < z := by linarith
  refine ⟨z*a,by positivity,fun R hR => ?_⟩
  have hr : 0 < R := by linarith
  have hsq : 1 ≤ R^2 := by nlinarith only [hR,sq_nonneg (R-1)]
  have hh : a*(R^2)^p ≤ (2*R^2+1)^p := by
    rcases le_total 0 p with hp | hp
    · exact (mul_le_of_le_one_left (Real.rpow_nonneg (sq_nonneg _) _) (min_le_left _ _)).trans
        (Real.rpow_le_rpow (sq_nonneg _) (by linarith) hp)
    · calc
        _ ≤ 3^p*(R^2)^p := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (3*R^2)^p := (Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg _)).symm
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp
  have he : (R^2)^p*R=R^(z-1) := by
    rw [← Real.rpow_natCast_mul hr.le,← Real.rpow_add_one hr.ne']
    congr 1; dsimp [p]; push_cast; ring
  rw [← he]; dsimp only [rowCoefficient]
  change z*a*((R^2)^p*R) ≤ 2*(z/2)*R*(2*R^2+1)^p
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hz₀.le hr.le)]

theorem good_gain_bound {z : ℝ} (hz : 1 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H B q N : ℕ} (T R : ℝ) (h : Fin H) (j : Fin B) (u : Fin N → ℝ)
      (x : Ambient B q N), 12 ≤ R → normSq u=1 → dot x (reserveVector u)=0 →
      euclideanDistance x (anchor T R h j) ≤ 2 →
      |rowGain T R z h u x-rowCoefficient R z*score x| ≤ C*R^(z-2) := by
  obtain ⟨C,hC,hgood⟩ := CoarseGrid.good_row_gain hz
  refine ⟨C,hC,?_⟩
  intro H B q N T R h j u x hR hu hx hρ
  let o := origin (B:=B) (q:=q) (N:=N) T h
  let b := anchor (q:=q) (N:=N) T R h j
  let a := b-o
  let v := x-b
  have hRp : 0 ≤ R := by linarith
  have he : a+v=x-o := by dsimp only [a,v]; abel
  have ha : normSq a=R^2 := by
    have hh := congrArg (fun t : ℝ => t^2) (anchor_radius (q:=q) (N:=N) T R hRp h j)
    rw [euclideanDistance_comm,euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _),
      squaredDistance_eq_normSq_sub] at hh
    exact hh
  have hv : normSq v ≤ 4 := by
    have hh := pow_le_pow_left₀ (euclideanDistance_nonneg _ _) hρ 2
    rw [euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _),squaredDistance_eq_normSq_sub] at hh
    exact_mod_cast hh
  have hax (i : Fin q) : dot a (rowVector i)=0 := by
    dsimp only [a,b,o]; rw [dot_comm,dot_sub_right,dot_comm _ (anchor T R h j),row_anchor,
      dot_comm _ (origin T h),row_origin,sub_zero]
  have hxu : dot (x-o) (reserveVector u)=0 := by
    rw [dot_comm,dot_sub_right,dot_comm _ x,hx,dot_comm _ o,reserve_origin,sub_zero]
  have hlocal := hgood R hR a v (reserveVector u) rowVector ha hv (reserve_unit u hu) (he ▸ hxu) row_unit hax
  dsimp only at hlocal
  rw [he,CoarseGrid.row_comparison (x-o) _ _ hRp (reserve_unit u hu) hxu row_unit] at hlocal
  rw [squaredDistance_eq,normSq_smul,reserve_unit u hu,dot_smul_right,hxu,mul_one,mul_zero,mul_zero,sub_zero] at hlocal
  rw [rowGain,row_gain _ _ _ hRp h u hu x hx]
  change |(normSq (x-o)+R^2)^(z/2)-(normSq (x-o)+R^2-2*R*score (x-o))^(z/2)-
    rowCoefficient R z*score x| ≤ _
  rw [← score_translate T h x]
  exact hlocal

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Real Finset

theorem good_square_budget {Y : Type*} (g : Finset Y) (w ρ : Y → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hr : ∀ x ∈ g, ρ x ∈ Set.Icc (1/2:ℝ) 2)
    {n ε K : ℝ} (hn : 0 ≤ n) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hK : 0 ≤ K)
    (hm : ∑ x ∈ g, w x ≤ (1+ε)*n)
    (he : ∑ x ∈ g, w x*(ρ x-1)^2 ≤ K*(ε*n)) :
    ∑ x ∈ g, w x*(ρ x)^2 ≤ n+(ε+3*sqrt (2*K)*sqrt ε)*n := by
  let e := fun x => |ρ x-1|
  have hcs := coarse_snapping_error g w e e hw (fun _ => abs_nonneg _) zero_le_one
    (fun x _ => by dsimp only [e]; simp)
  rw [abs_of_nonneg (sum_nonneg (fun x _ => mul_nonneg (hw x) (abs_nonneg _))),one_mul] at hcs
  have h' : ∑ x ∈ g, w x*(ρ x)^2 ≤ (∑ x ∈ g, w x)+3*∑ x ∈ g, w x*e x := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have h := hr x hx
    have hh : (ρ x)^2-1 ≤ 3*|ρ x-1| := by
      calc
        _ = (ρ x-1)*(ρ x+1) := by ring
        _ ≤ |ρ x-1| *(ρ x+1) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [h.1])
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (show ρ x+1 ≤ 3 by linarith [h.2]) (abs_nonneg (ρ x-1))]
    dsimp only [e]
    linarith only [mul_le_mul_of_nonneg_left hh (hw x)]
  have hmass : ∑ x ∈ g, w x ≤ 2*n := hm.trans (by linarith only [mul_le_mul_of_nonneg_right hε₁ hn])
  have henergy : ∑ x ∈ g, w x*e x^2 ≤ K*(ε*n) := by simpa only [e,sq_abs] using he
  have hs := Real.sqrt_le_sqrt (mul_le_mul hmass henergy (sum_nonneg (fun x _ => mul_nonneg (hw x) (sq_nonneg _))) (by positivity))
  have hs' : sqrt (2*n*(K*(ε*n))) = sqrt (2*K)*sqrt ε*n := by
    rw [show 2*n*(K*(ε*n))=(2*K)*ε*n^2 by ring,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq hn]
  linarith only [h',hm,hcs,hs,hs']

theorem row_capture_budget {Y : Type*} (g b : Finset Y) (w a gain : Y → ℝ)
    (hw : ∀ y ∈ g, 0 ≤ w y) {z R n ε C A K F : ℝ}
    (hR : 1 ≤ R) (hn : 0 ≤ n) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hA : 0 < A)
    (hscale : A*R^(z-1) ≤ rowCoefficient R z)
    (hm : ∑ y ∈ g, w y ≤ 2*n)
    (hi : |inputGain R z-rowCoefficient R z| ≤ C*R^(z-2))
    (hg : ∀ y ∈ g, |gain y-rowCoefficient R z*a y| ≤ C*R^(z-2))
    (hb : ∑ y ∈ b, w y*gain y ≤ K*R^z*(ε*n))
    (hpair : n*inputGain R z ≤ (∑ y ∈ g, w y*gain y)+(∑ y ∈ b, w y*gain y)+F*R^z*(ε*n))
    (hK : 0 ≤ K) (hF : 0 ≤ F) :
    n-((3*C/A)*R⁻¹+((K+F)/A)*(ε*R))*n ≤ ∑ y ∈ g, w y*a y := by
  have hr : 0 < R := by linarith
  have hp := Real.rpow_pos_of_pos hr (z-1)
  have hcoef : 0 < rowCoefficient R z := (mul_pos hA hp).trans_le hscale
  have ht := CoarseGrid.sum_row_capture g b w a gain hw hcoef hi hn hg hm hb
    (F:=0) (e:=F*R^z*(ε*n)) (by simpa using hpair) (by positivity)
  apply le_trans _ ht
  apply sub_le_sub_left
  rw [div_le_iff₀ hcoef]
  let S := ((3*C/A)*R⁻¹+((K+F)/A)*(ε*R))*n
  have hs : 0 ≤ S := by dsimp [S]; positivity
  have hmul := mul_le_mul_of_nonneg_left hscale hs
  apply le_trans _ hmul
  have he : R^(z-2)=R^(z-1)*R⁻¹ := by rw [show z-2=(z-1)-1 by ring, Real.rpow_sub_one hr.ne',div_eq_mul_inv]
  have he' : R^z=R^(z-1)*R := by rw [← Real.rpow_add_one hr.ne']; congr 1; ring
  dsimp only [S]
  rw [he,he']
  field_simp
  ring_nf
  exact le_rfl

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Real Finset

theorem general_movement {z : ℝ} (hz : 1 ≤ z) (hne : z ≠ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B q N H k : ℕ} [NeZero H] [NeZero B] [NeZero q]
      (R ε : ℝ), 0 < ε → ε ≤ 1 → 12 ≤ R → R^z ≤ H → (H:ℝ) ≤ 2*R^z →
      ∀ (Q : WeightedPointSet (Ambient B q N)) (u : Fin N → ℝ), normSq u=1 →
      (∀ x ∈ Q.support, dot x (reserveVector u)=0) → H*B+q+1 ≤ k → Q.supportSize < N →
      let T := 100*R/ε
      let n : ℝ := (H*q*B:ℕ)
      let ρ := nearestDistance (anchorQuery (H:=H) (B:=B) (q:=q) (N:=N) T R)
      let g := Q.support.filter (fun x => ρ x ∈ Set.Icc (1/2:ℝ) 2)
      let b := Q.support.filter (fun x => ρ x ∉ Set.Icc (1/2:ℝ) 2)
      IsUnconstrainedCoreset (WeightedPointSet.ofFinset (input (H:=H) T R)) Q k z ε →
      (∑ x ∈ g, Q.weight x*squaredDistance x (snapSite (H:=H) T R x)) ≤
        C*(ε*R+R⁻¹+sqrt ε)*n ∧ (∑ x ∈ b, Q.weight x*(1+ρ x^z)) ≤ C*ε*n := by
  classical
  obtain ⟨K,hK,hRad⟩ := radial hz hne
  obtain ⟨A,hA,hcoef⟩ := row_coefficient_lower hz
  obtain ⟨L,hL,hgood⟩ := good_gain_bound hz
  let F := 2*(1+4^z)+5*z*2^(z-1)
  let S := (4^z*K+2*F)/A
  let V := 3*L/A
  let C := K+4+3*sqrt (2*K)+2*S+2*V
  have hz₀ : 0 ≤ z := by linarith
  have hF : 0 < F := by dsimp [F]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro B q N H k _ _ _ R ε hε hε₁ hR hH hH' Q u hu hQu hk hN T n ρ g b hc
  have hr : 0 < R := by linarith
  have ht : 0 < T := by dsimp only [T]; positivity
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  have hK' : K ≤ C := by dsimp [C]; linarith [Real.sqrt_nonneg (2*K)]
  obtain ⟨her,hbad⟩ := hRad T R ε ht.ne' hr.ne' (by omega) Q hc hN
  change (∑ x ∈ b, Q.weight x*(1+ρ x^z)) ≤ K*(ε*n) at hbad
  have hm := mass_estimate T R z ε hz₀ ht.ne' hr.ne' Q u hu (by omega) hc
  have hmass : ∑ x ∈ g, Q.weight x ≤ (1+ε)*n := by
    apply le_trans (b:=Q.mass) _ hm
    simp only [WeightedPointSet.mass,WeightedPointSet.sum,mul_one]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => Q.nonneg x)
  have hmass' := hmass.trans (show (1+ε)*n ≤ 2*n by linarith only [mul_le_mul_of_nonneg_right hε₁ hn])
  let gain := fun x : Ambient B q N => rowGain T R z (owner (H:=H) T R x).1 u x
  let anc := fun x : Ambient B q N => anchor (q:=q) (N:=N) T R (owner (H:=H) T R x).1 (owner (H:=H) T R x).2
  have hd (x) : euclideanDistance x (anc x)=ρ x := owner_distance _ _ _
  have hloc (x) (hx : x ∈ g) : |gain x-rowCoefficient R z*score x| ≤ L*R^(z-2) :=
    hgood T R _ (owner (H:=H) T R x).2 u x hR hu (hQu x (mem_filter.mp hx).1)
      ((hd x).le.trans (mem_filter.mp hx).2.2)
  let p := point (N:=N) T R ((0:Fin H),(0:Fin q),(0:Fin B))
  have hp : euclideanDistance p (anchor T R (0:Fin H) (0:Fin B)) ≤ 2 := by
    dsimp only [p]; rw [euclideanDistance,anchor_square]; simp [squaredDistance]
  have hi := hgood T R (0:Fin H) (0:Fin B) u p hR hu (point_reserve T R _ u) hp
  have hp' : score p=1 := (score_translate T (0:Fin H) p).symm.trans (point_score T R _)
  rw [hp',mul_one,input_gain T R z hr.le _ u hu] at hi
  have hG : ∑ x ∈ b, Q.weight x*gain x ≤ (4^z*K)*R^z*(ε*n) := by
    calc
      _ ≤ 4^z*R^z*(∑ x ∈ b, Q.weight x*(1+ρ x^z)) := by
        rw [mul_sum]; apply sum_le_sum; intro x _
        let h := (owner (H:=H) T R x).1
        have hbase (i : Unit) : euclideanDistance (origin T h) (baseCenters (B:=B) (q:=q) T R h u i) ≤ 2*R := by
          change euclideanDistance _ (rowCenters T R h u none) ≤ _; rw [row_radius _ _ hr.le _ _ hu]; linarith
        have hrow (i : Option (Fin q)) : euclideanDistance (origin T h) (rowCenters (B:=B) T R h u i) ≤ 2*R := by
          rw [row_radius _ _ hr.le _ _ hu]; linarith
        have hh := (abs_le.mp (owned_bad_bound T R z (by linarith) hz₀ h _ _ hbase hrow x rfl)).2
        change gain x ≤ 4^z*R^z*(1+ρ x^z) at hh
        linarith only [mul_le_mul_of_nonneg_left hh (Q.nonneg x)]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hbad (show 0 ≤ 4^z*R^z by positivity)]
  have hpair := aggregate_row_gain R z ε hz hε hε₁ (by linarith) hH Q u hu hk hc
  have hsplit : (∑ x ∈ g, Q.weight x*gain x)+(∑ x ∈ b, Q.weight x*gain x)=Q.sum gain := by
    exact sum_filter_add_sum_filter_not _ _ _
  change n*inputGain R z ≤ Q.sum gain+H*(F*ε*n) at hpair
  rw [← hsplit] at hpair
  have hpair' : n*inputGain R z ≤ (∑ x ∈ g, Q.weight x*gain x)+(∑ x ∈ b, Q.weight x*gain x)+2*F*R^z*(ε*n) := by
    linarith only [hpair,mul_le_mul_of_nonneg_right hH' (show 0 ≤ F*ε*n by positivity)]
  have hrow := row_capture_budget g b Q.weight score gain (fun x _ => Q.nonneg x) (by linarith : 1 ≤ R)
    hn hε.le hL.le hA (hcoef R (by linarith)) hmass' hi hloc hG hpair' (by positivity) (by positivity)
  change n-(V*R⁻¹+S*(ε*R))*n ≤ _ at hrow
  have hs := good_square_budget g Q.weight ρ Q.nonneg (fun x hx => (mem_filter.mp hx).2)
    hn hε.le hε₁ hK.le hmass her
  have hsq (x) : squaredDistance x (anc x) = ρ x^2 := by
    rw [← hd,euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _)]
  have hsn := CoarseGrid.total_snap_square g Q.weight (fun x _ => Q.nonneg x) id anc rowVector row_unit
    (fun x _ i => row_anchor T R _ _ i) (by simpa only [add_mul,one_mul] using hmass)
    (by simpa only [id_eq,hsq] using hs) hrow
  refine ⟨hsn.trans ?_,hbad.trans ?_⟩
  · have hεR : ε ≤ ε*R := le_mul_of_one_le_right hε.le (by linarith)
    have hr' : 0 ≤ R⁻¹ := by positivity
    have hε' := Real.sqrt_nonneg ε
    apply le_trans (b:=(2*ε+3*sqrt (2*K)*sqrt ε+2*V*R⁻¹+2*S*(ε*R))*n) (by ring_nf; exact le_rfl)
    apply mul_le_mul_of_nonneg_right _ hn
    dsimp only [C]
    nlinarith only [hεR,mul_nonneg hK.le (show 0 ≤ ε*R+R⁻¹+sqrt ε by positivity),
      mul_nonneg (Real.sqrt_nonneg (2*K)) (show 0 ≤ ε*R+R⁻¹ by positivity),
      mul_nonneg hS (add_nonneg hr' hε'),mul_nonneg hV (show 0 ≤ ε*R+sqrt ε by positivity),hr',hε',hεR,hε.le]
  · linarith only [mul_le_mul_of_nonneg_right hK' (mul_nonneg hε.le hn)]

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Real Finset

theorem good_sparse_copy {Y : Type*} {H : ℕ} [NeZero H] (s : Finset Y) (wh : Y → Fin H)
    (good : Y → Prop) [DecidablePred good] (w r bad : Y → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hr : ∀ x, 0 ≤ r x) (hb : ∀ x, 0 ≤ bad x)
    {M e b : ℝ} (hM : 0 < M) (he : 0 < e) (hb' : 0 < b)
    (hk : (s.card:ℝ) ≤ H*M/16) (hmass : ∑ x ∈ s, w x ≤ 2*(H*M))
    (hmov : ∑ x ∈ s.filter good, w x*r x^2 ≤ e*(H*M))
    (hbad : ∑ x ∈ s.filter (fun x => ¬ good x), bad x ≤ b*(H*M)) :
    ∃ h : Fin H, let t := s.filter (fun x => wh x=h)
      (t.card:ℝ) ≤ M/2 ∧ (∑ x ∈ t.filter good, w x*r x) ≤ 4*sqrt (2*e)*M ∧
      (∑ x ∈ t.filter (fun x => ¬ good x), bad x) ≤ 4*b*M := by
  classical
  let n := (H:ℝ)*M
  have hn : 0 ≤ n := mul_nonneg (Nat.cast_nonneg _) hM.le
  have hm := (sum_le_sum_of_subset_of_nonneg (filter_subset good s) (fun x _ _ => hw x)).trans hmass
  have hs := coarse_snapping_error (s.filter good) w r r hw hr zero_le_one
    (fun x _ => by rw [abs_of_nonneg (hr x),one_mul])
  rw [one_mul,abs_of_nonneg (sum_nonneg (fun x _ => mul_nonneg (hw x) (hr x)))] at hs
  have hh := mul_le_mul hm hmov (sum_nonneg (fun x _ => mul_nonneg (hw x) (sq_nonneg (r x))))
    (show 0 ≤ 2*((H:ℝ)*M) by positivity)
  change _ ≤ 2*n*(e*n) at hh
  have hs' := hs.trans (Real.sqrt_le_sqrt hh)
  rw [show 2*n*(e*n)=(2*e)*n^2 by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq hn] at hs'
  obtain ⟨h,ht,hm',hb''⟩ := choose_copy s wh (fun x => if good x then w x*r x else 0)
    (fun x => if ¬ good x then bad x else 0)
    (fun x => by split <;> first | exact mul_nonneg (hw x) (hr x) | exact le_rfl) (fun x => by split <;> first | exact hb x | exact le_rfl)
    hM (show 0 < sqrt (2*e)*M by positivity) (mul_pos hb' hM) hk
    (by rw [← sum_filter]; dsimp only [n] at hs'; linarith only [hs'])
    (by rw [← sum_filter]; linarith only [hbad])
  refine ⟨h,ht,?_,?_⟩
  · rw [sum_filter]; simpa only [mul_assoc] using hm'
  · rw [sum_filter]; simpa only [mul_assoc] using hb''

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Real Finset

theorem snap_near_anchor {H B q N : ℕ} [NeZero H] [NeZero B] (T R : ℝ) (hR : 4 ≤ R)
    (hT : 20*R ≤ T) (h : Fin H) (x : Ambient B q N) (hx : (owner T R x).1=h) :
    let p := snapSite (H:=H) T R x
    euclideanDistance p (origin T h) ≤ T/10 ∧ nearestDistance (anchorQuery (H:=H) T R) p ≤ 1 := by
  intro p
  dsimp only [p]
  rw [snap_cell T R h x hx]
  cases CoarseGrid.rowChoice x rowVector with
  | some i =>
    exact ⟨point_near T R (h,i,_) hR hT,(input_shell T R (h,i,_)).le⟩
  | none =>
    let j := (owner (H:=H) T R x).2
    change euclideanDistance (anchor T R h j) (origin T h) ≤ _ ∧
      nearestDistance (anchorQuery (H:=H) T R) (anchor (N:=N) (q:=q) T R h j) ≤ 1
    constructor
    · rw [euclideanDistance_comm,anchor_radius T R (by linarith)]; linarith
    · let e := Fintype.equivFin (Fin H × Fin B)
      have hh := nearestDistance_le (anchorQuery (H:=H) T R) (anchor (N:=N) (q:=q) T R h j) (e (h,j))
      have he : anchorQuery (q:=q) (N:=N) T R (e (h,j)) = anchor T R h j := by simp [anchorQuery,e]
      rw [he,euclideanDistance_self] at hh; linarith

theorem local_power_stability {d : ℕ} {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → Euclidean d) (C' : J → Euclidean d) (x y : Euclidean d) {z R : ℝ}
    (hz : 1 ≤ z) (hR : 0 < R)
    (hx : labeledDistance C x ≤ R) (hy : labeledDistance C y ≤ R)
    (hx' : labeledDistance C' x ≤ R) (hy' : labeledDistance C' y ≤ R) :
    |(labeledDistance C x^z-labeledDistance C' x^z)-(labeledDistance C y^z-labeledDistance C' y^z)| ≤
        2*(z*R^(z-1))*euclideanDistance x y := by
  let e := (Fintype.equivFin I).symm
  let e' := (Fintype.equivFin J).symm
  haveI : Nonempty (Fin (Fintype.card I)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  haveI : Nonempty (Fin (Fintype.card J)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  have h (p) : nearestDistance (C ∘ e) p = labeledDistance C p :=
    finiteMin_equivalence e (fun i => euclideanDistance p (C i))
  have h' (p) : nearestDistance (C' ∘ e') p = labeledDistance C' p :=
    finiteMin_equivalence e' (fun i => euclideanDistance p (C' i))
  simpa only [h,h'] using coarse_paired_query_change (C ∘ e) (C' ∘ e') x y hz hR
    ((h x).le.trans hx) ((h y).le.trans hy) ((h' x).le.trans hx') ((h' y).le.trans hy')

theorem snap_stability {H B q N : ℕ} [NeZero H] [NeZero B] {I J : Type}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (T R z : ℝ) (hR : 4 ≤ R)
    (hT : 20*R ≤ T) (hz : 1 ≤ z) (h : Fin H) (x : Ambient B q N) (hx : (owner T R x).1=h)
    (hρ : nearestDistance (anchorQuery (H:=H) T R) x ≤ 2)
    (C : I → Ambient B q N) (C' : J → Ambient B q N)
    (hC : ∀ i, euclideanDistance (origin T h) (C i) ≤ 2*R)
    (hC' : ∀ i, euclideanDistance (origin T h) (C' i) ≤ 2*R) :
    let p := snapSite (H:=H) T R x
    |(labeledDistance C p^z-labeledDistance C' p^z)-(labeledDistance C x^z-labeledDistance C' x^z)| ≤
      2*z*4^(z-1)*R^(z-1)*euclideanDistance x p := by
  intro p
  have hRp : 0 < R := by linarith
  obtain ⟨hp,hp'⟩ := snap_near_anchor T R hR hT h x hx
  have ho := near_owner T R hRp.le hT (by linarith) h p hp
  have hb {L : Type} [Fintype L] [Nonempty L] (F : L → Ambient B q N)
      (hF : ∀ i, euclideanDistance (origin T h) (F i) ≤ 2*R) :
      labeledDistance F p ≤ 4*R ∧ labeledDistance F x ≤ 4*R := by
    have hh := (abs_le.mp (local_owner_distance T R hRp.le h F hF p ho)).2
    have hh' := (abs_le.mp (local_owner_distance T R hRp.le h F hF x hx)).2
    change nearestDistance _ p ≤ 1 at hp'
    constructor <;> linarith
  have ht := local_power_stability C C' p x hz (show 0 < 4*R by positivity)
    (hb C hC).1 (hb C hC).2 (hb C' hC').1 (hb C' hC').2
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hRp.le,euclideanDistance_comm p x] at ht
  linarith only [ht]

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Finset Real

theorem snapped_sum {Y I : Type*} [Fintype I] [DecidableEq I] (sites : Finset Y)
    (w : Y → ℝ) (label : Y → Option I) (D : I → ℝ) :
    ∑ y ∈ sites, w y*(label y).elim 0 D =
      ∑ i, (∑ y ∈ sites with label y=some i, w y)*D i := by
  classical
  rw [← sum_fiberwise sites label, Fintype.sum_option]
  have H (i : Option I) : (∑ y ∈ sites with label y=i, w y*(label y).elim 0 D) =
      (∑ y ∈ sites with label y=i, w y)*i.elim 0 D := by
    rw [sum_mul]; exact sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])
  simp only [H,Option.elim_none,Option.elim_some,mul_zero,zero_add]

theorem snapped_missing {Y I : Type*} [Fintype I] [DecidableEq I] (sites : Finset Y)
    (w : Y → ℝ) (label : Y → Option I) (hs : 2*sites.card ≤ Fintype.card I) :
    ∃ missing : Finset I, Fintype.card I ≤ 2*missing.card ∧
      ∀ i ∈ missing, (∑ y ∈ sites with label y=some i, w y)=0 := by
  classical
  let occupied := univ.filter (fun i : I => some i ∈ sites.image label)
  have hcard : occupied.card ≤ sites.card := by
    have hh : occupied.image some ⊆ sites.image label := by
      intro i hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi; exact (mem_filter.mp hj).2
    have h := card_le_card hh
    rw [card_image_of_injective _ (Option.some_injective I)] at h
    exact h.trans card_image_le
  refine ⟨univ \ occupied,by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega,?_⟩
  intro i hi
  have hnot : some i ∉ sites.image label := by
    intro hh; exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hempty : sites.filter (fun y => label y = some i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy; obtain ⟨hy,he⟩ := mem_filter.mp hy; exact hnot (mem_image.mpr ⟨y,hy,he⟩)
  rw [hempty,sum_empty]

theorem sparse_ambient_witness {z : ℝ} (hz : 1 ≤ z) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Y : Type*} {H B q N : ℕ} (h : Fin H) (T R : ℝ), 4 ≤ R → (B:ℝ) ≤ R^2 →
      ∀ u : Fin N → ℝ, normSq u = 1 → ∀ sites : Finset Y, ∀ w : Y → ℝ,
      ∀ label : Y → Option (Fin q × Fin B), 2*sites.card ≤ q*B →
      ∃ pos neg : Fin q → Fin B → Bool,
        let cost := fun (v : Fin q → Fin B → Bool) (a : Fin q × Fin B) =>
          finiteMin (fun i : Option (Fin q) =>
            squaredDistance (point T R (h,a.1,a.2))
              (lift (T*h) u (CoarseGrid.center R (1/8) v i))^(z/2))
        let D := fun a => cost pos a-cost neg a
        c*R^(z-1)*(q*B)/2 ≤ (∑ y ∈ sites, w y*(label y).elim 0 D) - ∑ a, D a := by
  obtain ⟨c,hc,H⟩ := ambient_witness hz
  refine ⟨c,hc,?_⟩
  intro Y hCount B q N h T R hR hB u hu sites w label hs
  obtain ⟨missing,hm,hw⟩ := snapped_missing sites w label (by simpa using hs)
  obtain ⟨v,v',hv⟩ := H h T R hR hB u hu _ missing hw (by simpa using hm)
  refine ⟨v,v',?_⟩
  dsimp only at hv ⊢
  rw [snapped_sum,← sum_sub_distrib]
  apply hv.trans_eq
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  ring

theorem full_snapped_witness {z : ℝ} (hz : 1 ≤ z) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Y : Type*} {H B q N : ℕ} [NeZero B] (h : Fin H) (T R : ℝ),
      4 ≤ R → (B:ℝ) ≤ R^2 → 20*R ≤ T → ∀ u : Fin N → ℝ, normSq u = 1 →
      ∀ sites : Finset Y, ∀ w : Y → ℝ, ∀ label : Y → Option (Fin q × Fin B),
      ∀ dummy : Y → Fin B, 2*sites.card ≤ q*B →
      ∃ v v' : Fin q → Fin B → Bool,
        let D := fun x => labeledDistance (fullQuery T R u v h) x^z-labeledDistance (fullQuery T R u v' h) x^z
        let snap := fun y => (label y).elim (anchor T R h (dummy y)) (fun a => point T R (h,a))
        c*R^(z-1)*(q*B)/2 ≤ (∑ y ∈ sites, w y*D (snap y)) -
          (WeightedPointSet.ofFinset (input (H:=H) (B:=B) (q:=q) T R)).sum D := by
  classical
  obtain ⟨c,hc,hlocal⟩ := sparse_ambient_witness hz
  refine ⟨c,hc,?_⟩
  intro Y H B q N _ h T R hR hB hT u hu sites w label dummy hs
  obtain ⟨v,v',hv⟩ := hlocal h T R hR hB u hu sites w label hs
  refine ⟨v,v',?_⟩
  intro D snap
  rw [input_paired_cost T R u hu v v' h hR hB hT]
  dsimp only at hv
  simp_rw [← full_active_cost (by linarith : 0 ≤ z) T R u hu v h hR hB hT,
    ← full_active_cost (by linarith : 0 ≤ z) T R u hu v' h hR hB hT] at hv
  apply hv.trans_eq
  congr 1
  apply sum_congr rfl
  intro y _
  congr 1
  dsimp only [snap]
  cases hi : label y with
  | some a => rfl
  | none =>
    simp only [Option.elim_none]
    let x := anchor (q:=q) (N:=N) T R h (dummy y)
    have h₁ := full_dummy_square T R u hu v h hR hB hT (dummy y)
    have h₂ := full_dummy_square T R u hu v' h hR hB hT (dummy y)
    have h₃ : 0 ≤ labeledDistance (fullQuery T R u v h) x :=
      le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _)
    have h₄ : 0 ≤ labeledDistance (fullQuery T R u v' h) x :=
      le_finiteMin _ _ (fun _ => euclideanDistance_nonneg _ _)
    have he : labeledDistance (fullQuery T R u v h) x = labeledDistance (fullQuery T R u v' h) x :=
      (sq_eq_sq₀ h₃ h₄).mp (h₁.trans h₂.symm)
    change 0 = labeledDistance _ x^z-labeledDistance _ x^z
    rw [he,sub_self]

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Finset Real

theorem measured_copy {H B q N k : ℕ} [NeZero H] [NeZero B] (R ε z : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hz : 1 ≤ z) (hR : 4 ≤ R) (hB : (B:ℝ) ≤ R^2) (hH : R^z ≤ H)
    (Q : WeightedPointSet (Ambient B q N)) (u : Fin N → ℝ) (hu : normSq u=1) (hk : H*B+q+1 ≤ k)
    (h : Fin H) (v v' : Fin q → Fin B → Bool) :
    let T := 100*R/ε
    let ρ := nearestDistance (anchorQuery (H:=H) (B:=B) (q:=q) (N:=N) T R)
    let t := ownedSites T R h Q
    let g := t.filter (fun x => ρ x ∈ Set.Icc (1/2:ℝ) 2)
    let b := t.filter (fun x => ρ x ∉ Set.Icc (1/2:ℝ) 2)
    let D := fun x => labeledDistance (fullQuery T R u v h) x^z-labeledDistance (fullQuery T R u v' h) x^z
    IsUnconstrainedCoreset (WeightedPointSet.ofFinset (input (H:=H) T R)) Q k z ε →
    (∑ x ∈ g, Q.weight x*D (snapSite (H:=H) T R x)) -
      (WeightedPointSet.ofFinset (input (H:=H) T R)).sum D ≤
      (2*(1+4^z)+5*z*2^(z-1))*ε*(H*q*B:ℕ) +
      (2*z*4^(z-1)*R^(z-1))*(∑ x ∈ g, Q.weight x*euclideanDistance x (snapSite (H:=H) T R x))+
      4^z*R^z*(∑ x ∈ b, Q.weight x*(1+ρ x^z)) := by
  classical
  intro T ρ t g b D hc
  let C := fun (s : Fin q → Fin B → Bool) (i : Option (Fin q)) => lift (T*h) u (CoarseGrid.center R (1/8) s i)
  let d := fun x => labeledDistance (C v) x^z-labeledDistance (C v') x^z
  let P := WeightedPointSet.ofFinset (input (H:=H) (B:=B) (q:=q) (N:=N) T R)
  have hRp : 0 < R := by linarith
  have hT : 20*R ≤ T := (le_div_iff₀ hε).mpr (by nlinarith [mul_le_mul_of_nonneg_left hε₁ hRp.le])
  have hr (s : Fin q → Fin B → Bool) (i) : euclideanDistance (origin T h) (C s i) ≤ 2*R := by
    rw [lift_radius _ _ _ hu]
    exact Real.sqrt_le_iff.mpr ⟨by linarith,CoarseGrid.center_norm_bound (by linarith) hB s i⟩
  have howner (x) (hx : x ∈ t) : (owner T R x).1=h := (mem_filter.mp hx).2
  have hpd : P.sum D = ∑ a : Fin q × Fin B, d (point T R (h,a)) :=
    replace_input_difference T R z h (C v) (C v') (hr v) (hr v') hR hT
  have hp := (abs_le.mp (owned_coreset_comparison R z ε hz hε hε₁ h hR hH Q (C v) (C v')
    (by simpa [Nat.add_assoc] using hk) hc (hr v) (hr v'))).2
  let F := (2*(1+4^z)+5*z*2^(z-1))*ε*(H*q*B:ℕ)
  change (∑ x ∈ t, Q.weight x*d x)-(∑ a : Fin q × Fin B, d (point T R (h,a))) ≤ F at hp
  rw [← hpd] at hp
  have hsplit : (∑ x ∈ g, Q.weight x*d x)+(∑ x ∈ b, Q.weight x*d x)=∑ x ∈ t, Q.weight x*d x :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← hsplit] at hp
  have hb : -(∑ x ∈ b, Q.weight x*d x) ≤ 4^z*R^z*(∑ x ∈ b, Q.weight x*(1+ρ x^z)) := by
    rw [← sum_neg_distrib,mul_sum]; apply sum_le_sum; intro x hx
    have hh := (abs_le.mp (owned_bad_bound T R z (by linarith) (by linarith) h _ _ (hr v) (hr v') x
      (howner x (mem_filter.mp hx).1))).1
    change -(4^z*R^z*(1+ρ x^z)) ≤ d x at hh
    linarith only [mul_le_mul_of_nonneg_left hh (Q.nonneg x)]
  have hg : (∑ x ∈ g, Q.weight x*D (snapSite (H:=H) T R x))-(∑ x ∈ g, Q.weight x*d x) ≤
      (2*z*4^(z-1)*R^(z-1))*(∑ x ∈ g, Q.weight x*euclideanDistance x (snapSite (H:=H) T R x)) := by
    rw [← sum_sub_distrib,mul_sum]; apply sum_le_sum; intro x hx
    have ho := howner x (mem_filter.mp hx).1
    have hn := (snap_near_anchor T R hR hT h x ho).1
    have he : D (snapSite (H:=H) T R x)=d (snapSite (H:=H) T R x) := by
      dsimp only [D,d]; rw [active_minimum T R u hu v h hR hB hT _ hn,
        active_minimum T R u hu v' h hR hB hT _ hn]
    have hh := (abs_le.mp (snap_stability T R z hR hT hz h x ho (mem_filter.mp hx).2.2
      _ _ (hr v) (hr v'))).2
    change d _-d x ≤ _ at hh
    rw [he]; linarith only [mul_le_mul_of_nonneg_left hh (Q.nonneg x)]
  change _-P.sum D ≤ F+_+_
  linarith only [hp,hb,hg]

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Real Finset

theorem labeled_quadratic_query_change {d : ℕ} {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → Euclidean d) (C' : J → Euclidean d) (x y : Euclidean d)
    {R : ℝ} (hR : 0 ≤ R) (hC : ∀ i, normSq (C i) ≤ R^2)
    (hC' : ∀ i, normSq (C' i) ≤ R^2) :
    |(finiteMin (squaredDistance x ∘ C) - finiteMin (squaredDistance x ∘ C')) -
      (finiteMin (squaredDistance y ∘ C) - finiteMin (squaredDistance y ∘ C'))| ≤
      4 * R * euclideanDistance x y := by
  have h {L : Type} [Fintype L] [Nonempty L] (F : L → Euclidean d)
      (hF : ∀ i, normSq (F i) ≤ R^2) (u v : Euclidean d) :
      finiteMin (squaredDistance u ∘ F) - finiteMin (squaredDistance v ∘ F) ≤
        normSq u - normSq v + 2 * R * euclideanDistance u v := by
    obtain ⟨i, hi⟩ := finiteMin_attained (squaredDistance v ∘ F)
    have hu := finiteMin_le (squaredDistance u ∘ F) i
    have hd : normSq (u-v) ≤ euclideanDistance u v ^ 2 := by
      rw [euclideanDistance, Real.sq_sqrt (squaredDistance_nonneg _ _), squaredDistance_eq_normSq_sub]
    have hs := measurement_dot_bound (u-v) (F i) (euclideanDistance_nonneg _ _) hR hd (hF i)
    rw [dot_comm, dot_sub_right, dot_comm _ u, dot_comm _ v] at hs
    simp only [Function.comp_apply, squaredDistance_eq] at hi hu
    linarith [(abs_le.mp hs).1]
  have hc := h C hC x y
  have hd := h C' hC' x y
  have hc' := h C hC y x
  have hd' := h C' hC' y x
  rw [euclideanDistance_comm y x] at hc' hd'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem local_quadratic_stability {d : ℕ} {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (C : I → Euclidean d) (C' : J → Euclidean d) (o x y : Euclidean d) (R : ℝ) (hR : 0 ≤ R)
    (hC : ∀ i, euclideanDistance o (C i) ≤ 2*R) (hC' : ∀ i, euclideanDistance o (C' i) ≤ 2*R) :
    |(labeledDistance C x^2-labeledDistance C' x^2)-(labeledDistance C y^2-labeledDistance C' y^2)| ≤
      8*R*euclideanDistance x y := by
  have hd (p v : Euclidean d) : squaredDistance (p-o) (v-o) = squaredDistance p v := by
    rw [squaredDistance_eq_normSq_sub,squaredDistance_eq_normSq_sub]
    congr 1; abel
  have hn (v : Euclidean d) (hv : euclideanDistance o v ≤ 2*R) : normSq (v-o) ≤ (2*R)^2 := by
    have hh := pow_le_pow_left₀ (euclideanDistance_nonneg o v) hv 2
    rwa [euclideanDistance_comm o v,euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _),
      squaredDistance_eq_normSq_sub] at hh
  have h := labeled_quadratic_query_change (fun i => C i-o) (fun j => C' j-o) (x-o) (y-o)
    (by linarith : 0 ≤ 2*R) (fun i => hn _ (hC i)) (fun j => hn _ (hC' j))
  rw [labeled_square,labeled_square,labeled_square,labeled_square]
  simp only [Function.comp_def,hd,euclideanDistance] at h
  simpa only [euclideanDistance,show 4*(2*R)=8*R by ring] using h

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Real Finset

theorem quadratic_discrepancy {H B q N k : ℕ} [NeZero H] [NeZero B] [NeZero q]
    (R ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR : 4 ≤ R) (hB : (B:ℝ) ≤ R^2)
    (hH : R^2 ≤ H) (hH' : (H:ℝ) ≤ 2*R^2)
    (Q : WeightedPointSet (Ambient B q N)) (u : Fin N → ℝ) (hu : normSq u=1)
    (hQu : ∀ x ∈ Q.support, dot x (reserveVector u)=0) (hk : H*B+q+1 ≤ k)
    (hs : (Q.supportSize:ℝ) < (H*q*B:ℕ)/16) :
    let T := 100*R/ε
    IsUnconstrainedCoreset (WeightedPointSet.ofFinset (input (H:=H) T R)) Q k 2 ε →
    ∃ h : Fin H, 2*(ownedSites T R h Q).card ≤ q*B ∧ ∀ v v' : Fin q → Fin B → Bool,
      let D := fun x => labeledDistance (fullQuery T R u v h) x^(2:ℝ)-labeledDistance (fullQuery T R u v' h) x^(2:ℝ)
      (∑ x ∈ ownedSites T R h Q, Q.weight x*D (snapSite (H:=H) T R x)) -
        (WeightedPointSet.ofFinset (input (H:=H) T R)).sum D ≤
        (480*sqrt (ε*R)+108*(ε*R))*R*((q:ℝ)*B) := by
  intro T hc
  obtain ⟨h,hcard,hm⟩ := quadratic_sparse_copy R ε hε hε₁ hR hH hH' Q u hu hQu hk hs hc
  refine ⟨h,hcard,?_⟩
  intro v v' D
  let C := fun (s : Fin q → Fin B → Bool) (i : Option (Fin q)) => lift (T*h) u (CoarseGrid.center R (1/8) s i)
  let d := fun x => labeledDistance (C v) x^2-labeledDistance (C v') x^2
  let t := ownedSites T R h Q
  have hRp : 0 < R := by linarith
  have hT : 20*R ≤ T := (le_div_iff₀ hε).mpr (by nlinarith [mul_le_mul_of_nonneg_left hε₁ hRp.le])
  have hr (s : Fin q → Fin B → Bool) (i) : euclideanDistance (origin T h) (C s i) ≤ 2*R := by
    rw [lift_radius _ _ _ hu]
    exact Real.sqrt_le_iff.mpr ⟨by linarith,CoarseGrid.center_norm_bound (by linarith) hB s i⟩
  have hnear (x) (hx : x ∈ t) : euclideanDistance (snapSite (H:=H) T R x) (origin T h) ≤ T/10 := by
    rw [snap_cell T R h x (mem_filter.mp hx).2]
    cases CoarseGrid.rowChoice x rowVector with
    | none =>
      change euclideanDistance (anchor T R h _) (origin T h) ≤ _
      rw [euclideanDistance_comm,anchor_radius T R hRp.le]; linarith
    | some i => exact point_near T R (h,i,_) hR hT
  have h₁ (x) (hx : x ∈ t) : D (snapSite (H:=H) T R x) = d (snapSite (H:=H) T R x) := by
    dsimp only [d,D]
    rw [active_minimum T R u hu v h hR hB hT _ (hnear x hx),
      active_minimum T R u hu v' h hR hB hT _ (hnear x hx),Real.rpow_two,Real.rpow_two]
  have hp := owned_coreset_comparison R 2 ε (by norm_num) hε hε₁ h hR (by rwa [Real.rpow_two])
    Q (C v) (C v') (by simpa [Nat.add_assoc] using hk) hc (hr v) (hr v')
  let P := WeightedPointSet.ofFinset (input (H:=H) (B:=B) (q:=q) (N:=N) T R)
  have hPD : P.sum D = ∑ a : Fin q × Fin B, d (point T R (h,a)) := by
    exact (replace_input_difference T R (2:ℝ) h (C v) (C v') (hr v) (hr v') hR hT).trans
      (by simp only [d,Real.rpow_two])
  have hpaired : (∑ x ∈ t, Q.weight x*d x)-P.sum D ≤ 54*ε*(H*q*B:ℕ) := by
    rw [hPD]
    have he : 2*(1+4^(2:ℝ))+5*(2:ℝ)*2^((2:ℝ)-1)=54 := by norm_num
    rw [he] at hp
    simpa only [d,t,Real.rpow_two] using (abs_le.mp hp).2
  have hchange : (∑ x ∈ t, Q.weight x*D (snapSite (H:=H) T R x)) -
      (∑ x ∈ t, Q.weight x*d x) ≤ 8*R*∑ x ∈ t, Q.weight x*euclideanDistance x (snapSite (H:=H) T R x) := by
    rw [← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro x hx
    rw [h₁ x hx,← mul_sub]
    have hh := (abs_le.mp (local_quadratic_stability (C v) (C v') (origin T h)
      (snapSite (H:=H) T R x) x R hRp.le (hr v) (hr v'))).2
    rw [euclideanDistance_comm _ x] at hh
    change d _-d _ ≤ _ at hh
    linarith only [mul_le_mul_of_nonneg_left hh (Q.nonneg x)]
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 8*R by positivity)
  have hN := mul_le_mul_of_nonneg_right hH' (show 0 ≤ 54*ε*((q:ℝ)*B) by positivity)
  change (∑ x ∈ t, Q.weight x*D (snapSite (H:=H) T R x))-P.sum D ≤ _
  push_cast at hpaired
  linarith only [hpaired,hchange,hm',hN]

theorem quadratic_coarse_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
      DistinctUnconstrainedHardInstance k 2 ε (c*coarseRate 2 k ε) := by
  obtain ⟨c,hc,hw⟩ := full_snapped_witness (z:=2) (by norm_num)
  let b := min 1 (c/2400)
  have hb : 0 < b := lt_min zero_lt_one (by positivity)
  apply coarse_rate_of_radius (a:=b^2) (R₀:=4) (b:=1/96) (by norm_num) (sq_pos_of_pos hb) (by norm_num) (by norm_num)
  intro k hk ε R hε hε₁ hR hbudget hprec
  let H := ⌈R^(2:ℝ)⌉₊
  let B := ⌊R^2⌋₊
  let q := k/2
  let N := H*q*B
  let T := 100*R/ε
  have hRp : 0 < R := by linarith
  have hsq : 1 ≤ R^2 := by nlinarith [mul_nonneg hRp.le (sub_nonneg.mpr hR)]
  have hH : R^2 ≤ H := by simpa only [H,Real.rpow_two] using Nat.le_ceil (R^(2:ℝ))
  have hH' : (H:ℝ) ≤ 2*R^2 := by
    have hh := Nat.ceil_lt_add_one (sq_nonneg R)
    dsimp only [H]; rw [Real.rpow_two]; linarith
  have hB : (B:ℝ) ≤ R^2 := Nat.floor_le (sq_nonneg R)
  haveI : NeZero H := ⟨by intro h; rw [h,Nat.cast_zero] at hH; linarith⟩
  haveI : NeZero B := ⟨(Nat.floor_pos.mpr hsq).ne'⟩
  haveI : NeZero q := ⟨by dsimp only [q]; omega⟩
  have hM : 0 < (q:ℝ)*B := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B))
  obtain ⟨_,hK,hn⟩ := coarse_grid_counts (z:=2) (by norm_num) hR k hk hbudget
  refine ⟨Fintype.card (Axis B q N), input (H:=H) (B:=B) (q:=q) (N:=N) T R,?_⟩
  intro Q hcore
  change (k:ℝ)*R^((2:ℝ)+2)/96 ≤ (N:ℝ)/16 at hn
  apply le_trans (b:=((N:ℕ):ℝ)/16) (by change (1/96:ℝ)*(_*_) ≤ _; linarith only [hn])
  by_contra! hs
  have hN : Q.supportSize < N := by
    have h₀ : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
    exact_mod_cast (show (Q.supportSize:ℝ) < N by linarith only [hs,h₀])
  obtain ⟨u,hu,hQu⟩ := reserve_block Q hN
  obtain ⟨h,ht,hupper⟩ := quadratic_discrepancy R ε hε hε₁.le hR hB hH hH' Q u hu hQu hK hs hcore
  let t := ownedSites T R h Q
  let label := fun x : Ambient B q N => (CoarseGrid.rowChoice x rowVector).map
    (fun i => (i,(owner (H:=H) T R x).2))
  let dummy := fun x : Ambient B q N => (owner (H:=H) T R x).2
  have hT : 20*R ≤ T := (le_div_iff₀ hε).mpr (by nlinarith [mul_le_mul_of_nonneg_left hε₁.le hRp.le])
  obtain ⟨v,v',hl⟩ := hw h T R hR hB hT u hu t Q.weight label dummy ht
  let D := fun x => labeledDistance (fullQuery T R u v h) x^(2:ℝ)-labeledDistance (fullQuery T R u v' h) x^(2:ℝ)
  have he (x) (hx : x ∈ t) : (label x).elim (anchor T R h (dummy x)) (fun a => point T R (h,a)) =
      snapSite (H:=H) T R x := by
    rw [snap_cell _ _ h x (mem_filter.mp hx).2]
    dsimp only [label,dummy]
    cases CoarseGrid.rowChoice x rowVector <;> rfl
  have hsum := sum_congr (s₁:=t) rfl (fun x hx => congrArg (fun p => Q.weight x*D p) (he x hx))
  change c*R^((2:ℝ)-1)*((q:ℝ)*B)/2 ≤ (∑ x ∈ t, Q.weight x*D _) - _ at hl
  rw [hsum] at hl
  have h := hl.trans (hupper v v')
  norm_num only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] at h
  have hh : c/2 ≤ 480*sqrt (ε*R)+108*(ε*R) := by
    apply le_of_mul_le_mul_right (a:=R*((q:ℝ)*B)) _ (by positivity)
    linarith only [h]
  have hδ : 0 ≤ ε*R := by positivity
  have hsmall := Real.sqrt_le_iff.mpr ⟨hb.le,hprec⟩
  have h₁ : b ≤ 1 := min_le_left _ _
  have h₂ : b ≤ c/2400 := min_le_right _ _
  have hδ' : ε*R ≤ b := hprec.trans (by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h₁)])
  linarith

end CapacitatedCoresets.CoarseInput
end
end

section
noncomputable section
namespace CapacitatedCoresets.CoarseInput
open Finset Real

theorem nonquadratic_coarse_rate {z : ℝ} (hz : 1 ≤ z) (hne : z ≠ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
      DistinctUnconstrainedHardInstance k z ε (c*coarseRate z k ε) := by
  classical
  obtain ⟨c,hc,hw⟩ := full_snapped_witness hz
  obtain ⟨C,hC,hmove⟩ := general_movement hz hne
  let F := 2*(1+4^z)+5*z*2^(z-1)
  let L := 2*z*4^(z-1)
  let K := 1+2*C+4*L+2*F+4*4^z*C
  have hz₀ : 0 < z := by linarith
  have hF : 0 < F := by dsimp [F]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hpow₄ : 0 < (4:ℝ)^z*C := by positivity
  obtain ⟨R₀,a,hR₀,ha,hprec⟩ := coarse_witness_precision (show 0 < c/2 by positivity) hK
  apply coarse_rate_of_radius (a:=a) (R₀:=max 12 R₀) (b:=1/96) hz ha (lt_max_of_lt_left (by norm_num)) (by norm_num)
  intro k hk ε R hε hε₁ hR' hbudget hsmall
  let H := ⌈R^z⌉₊
  let B := ⌊R^2⌋₊
  let q := k/2
  let N := H*q*B
  let M := (q:ℝ)*B
  let T := 100*R/ε
  have hR : 12 ≤ R := (le_max_left _ _).trans hR'
  have hRp : 0 < R := by linarith
  have hsq : 1 ≤ R^2 := by nlinarith [mul_nonneg hRp.le (sub_nonneg.mpr hR)]
  have hH : R^z ≤ H := Nat.le_ceil _
  have hRz := Real.one_le_rpow (by linarith : 1 ≤ R) hz₀.le
  have hH' : (H:ℝ) ≤ 2*R^z := by
    have hh := Nat.ceil_lt_add_one (Real.rpow_nonneg hRp.le z)
    change (⌈R^z⌉₊:ℝ) ≤ _; linarith
  have hB : (B:ℝ) ≤ R^2 := Nat.floor_le (sq_nonneg R)
  haveI : NeZero H := ⟨by intro h; rw [h,Nat.cast_zero] at hH; linarith⟩
  haveI : NeZero B := ⟨(Nat.floor_pos.mpr hsq).ne'⟩
  haveI : NeZero q := ⟨by dsimp only [q]; omega⟩
  have hM : 0 < M := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B))
  have hN : (N:ℝ)=(H:ℝ)*M := by dsimp only [N,M]; push_cast; ring
  obtain ⟨_,hbudget',hn⟩ := coarse_grid_counts hz (by linarith) k hk hbudget
  refine ⟨Fintype.card (Axis B q N),input (H:=H) (B:=B) (q:=q) (N:=N) T R,?_⟩
  intro Q hcore
  change (k:ℝ)*R^(z+2)/96 ≤ (N:ℝ)/16 at hn
  apply le_trans (b:=((N:ℕ):ℝ)/16) (by linarith only [hn])
  by_contra! hs
  have hsize : Q.supportSize < N := by
    have h₀ := Nat.cast_nonneg (α:=ℝ) N
    exact_mod_cast (show (Q.supportSize:ℝ) < N by linarith only [hs,h₀])
  obtain ⟨u,hu,hQu⟩ := reserve_block Q hsize
  let ρ := nearestDistance (anchorQuery (H:=H) (B:=B) (q:=q) (N:=N) T R)
  let good := fun x => ρ x ∈ Set.Icc (1/2:ℝ) 2
  let r := fun x : Ambient B q N => euclideanDistance x (snapSite (H:=H) T R x)
  let bad := fun x => Q.weight x*(1+ρ x^z)
  let η := ε*R+R⁻¹+sqrt ε
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨hm,hbad⟩ := hmove R ε hε hε₁.le hR hH hH' Q u hu hQu hbudget' hsize hcore
  have hmass := mass_estimate T R z ε hz₀.le (by dsimp only [T]; positivity) hRp.ne' Q u hu (by omega) hcore
  have hsum : ∑ x ∈ Q.support, Q.weight x ≤ 2*(H*M) := by
    change Q.mass ≤ (1+ε)*(N:ℝ) at hmass
    rw [hN] at hmass; simp only [WeightedPointSet.mass,WeightedPointSet.sum,mul_one] at hmass
    linarith only [hmass,mul_le_mul_of_nonneg_right hε₁.le (show 0 ≤ (H:ℝ)*M by positivity)]
  obtain ⟨h,ht,hm',hb'⟩ := good_sparse_copy Q.support (fun x => (owner (H:=H) T R x).1)
    good Q.weight r bad Q.nonneg (fun _ => euclideanDistance_nonneg _ _)
    (fun x => mul_nonneg (Q.nonneg x) (add_nonneg zero_le_one (Real.rpow_nonneg (nearestDistance_nonneg (anchorQuery (H:=H) (B:=B) (q:=q) (N:=N) T R) x) z)))
    hM (mul_pos hC hη) (mul_pos hC hε)
    (by rw [← hN]; exact hs.le) hsum
    (by rw [← hN]; simpa only [r,euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _)] using hm)
    (by rw [← hN]; exact hbad)
  let t := ownedSites T R h Q
  let g := t.filter good
  let b := t.filter (fun x => ¬good x)
  change (t.card:ℝ) ≤ M/2 at ht
  have hcard : 2*g.card ≤ q*B := by
    have hc' : (g.card:ℝ) ≤ t.card := by exact_mod_cast card_le_card (filter_subset good t)
    dsimp only [M] at ht
    exact_mod_cast (show (2:ℝ)*g.card ≤ (q:ℝ)*B by linarith)
  let label := fun x : Ambient B q N => (CoarseGrid.rowChoice x rowVector).map
    (fun i => (i,(owner (H:=H) T R x).2))
  let dummy := fun x : Ambient B q N => (owner (H:=H) T R x).2
  have hT : 20*R ≤ T := (le_div_iff₀ hε).mpr (by nlinarith [mul_le_mul_of_nonneg_left hε₁.le hRp.le])
  obtain ⟨v,v',hl⟩ := hw h T R (by linarith) hB hT u hu g Q.weight label dummy hcard
  let D := fun x => labeledDistance (fullQuery T R u v h) x^z-labeledDistance (fullQuery T R u v' h) x^z
  have he (x) (hx : x ∈ g) : (label x).elim (anchor T R h (dummy x)) (fun a => point T R (h,a)) =
      snapSite (H:=H) T R x := by
    have ht' : x ∈ t := (mem_filter.mp hx).1
    rw [snap_cell _ _ h x (mem_filter.mp ht').2]
    dsimp only [label,dummy]
    cases CoarseGrid.rowChoice x rowVector <;> rfl
  have hsum' := sum_congr (s₁:=g) rfl (fun x hx => congrArg (fun p => Q.weight x*D p) (he x hx))
  change c*R^(z-1)*((q:ℝ)*B)/2 ≤ (∑ x ∈ g, Q.weight x*D _) - _ at hl
  rw [hsum'] at hl
  have hupper := hl.trans (measured_copy R ε z hε hε₁.le hz (by linarith) hB hH Q u hu hbudget' h v v' hcore)
  change c*R^(z-1)*M/2 ≤ F*ε*(N:ℝ)+(L*R^(z-1))*(∑ x ∈ g, Q.weight x*r x)+4^z*R^z*(∑ x ∈ b, bad x) at hupper
  change (∑ x ∈ g, Q.weight x*r x) ≤ 4*sqrt (2*(C*η))*M at hm'
  change (∑ x ∈ b, bad x) ≤ 4*(C*ε)*M at hb'
  have hzpow := Real.rpow_pos_of_pos hRp (z-1)
  have hzpow' : R^z=R^(z-1)*R := by rw [← Real.rpow_add_one hRp.ne']; congr 1; ring
  have hA := mul_le_mul_of_nonneg_left hm' (show 0 ≤ L*R^(z-1) by positivity)
  have hBad := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 4^z*R^z by positivity)
  have hHcost := mul_le_mul_of_nonneg_right hH' (show 0 ≤ F*ε*M by positivity)
  rw [hN] at hupper
  rw [hzpow'] at hupper hBad hHcost
  have hnorm : c/2 ≤ 4*L*sqrt (2*(C*η))+(2*F+4*4^z*C)*(ε*R) := by
    apply le_of_mul_le_mul_right (a:=R^(z-1)*M) _ (by positivity)
    linarith only [hupper,hA,hBad,hHcost]
  have h₂ : 2*C ≤ K := by dsimp [K]; linarith only [hC,hF,hL,hpow₄]
  have h₃ : 4*L ≤ K := by dsimp [K]; linarith only [hC,hF,hL,hpow₄]
  have h₄ : 2*F+4*4^z*C ≤ K := by dsimp [K]; linarith only [hC,hF,hL]
  have hsqrt : sqrt (2*(C*η)) ≤ sqrt (K*η) := Real.sqrt_le_sqrt
    (by linarith only [mul_le_mul_of_nonneg_right h₂ hη.le])
  have hfin := hprec R ε T ((le_max_right _ _).trans hR') hε hsmall
    (div_le_div_of_nonneg_right (by linarith) hε.le)
  change K*(sqrt (K*η)+ε*R+R^2/T) < c/2 at hfin
  have hTpos : 0 < T := by dsimp [T]; positivity
  linarith only [hnorm,hfin,mul_le_mul h₃ hsqrt (sqrt_nonneg _) hK.le,
    mul_le_mul_of_nonneg_right h₄ (mul_nonneg hε.le hRp.le),
    mul_nonneg hK.le (div_nonneg (sq_nonneg R) hTpos.le)]

theorem coarse_grid_rate (z : ℝ) (hz : 1 ≤ z) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
      DistinctUnconstrainedHardInstance k z ε (c*coarseRate z k ε) := by
  rcases eq_or_ne z 2 with rfl | h
  · exact quadratic_coarse_rate
  · exact nonquadratic_coarse_rate hz h

end CapacitatedCoresets.CoarseInput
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

section
namespace CapacitatedCoresets

theorem lemma11_5_complete : Lemma11_5Statement := by
  intro z hz
  obtain ⟨c,hc,hgrid⟩ := CoarseInput.coarse_grid_rate z hz
  refine ⟨min c (1/1024),lt_min hc (by norm_num),?_⟩
  intro k hk ε hε hε₁
  have hb : 0 ≤ baselineRate k ε := by unfold baselineRate; positivity
  have hg : 0 ≤ coarseRate z k ε := mul_nonneg (Nat.cast_nonneg k)
    (le_min (Nat.cast_nonneg k) (Real.rpow_nonneg hε.le _))
  exact ⟨(hgrid k hk ε hε hε₁).mono (mul_le_mul_of_nonneg_right (min_le_left _ _) hg),
    (lemma11_5_baseline hz k hk hε hε₁).mono (mul_le_mul_of_nonneg_right (min_le_right _ _) hb)⟩

end CapacitatedCoresets
end

open CapacitatedCoresets
theorem solution : ∀ z : ℝ, 1 ≤ z → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      DistinctUnconstrainedHardInstance k z ε (c * ((k : ℝ) * min (k : ℝ) (ε ^ (-(z + 2))))) ∧
      DistinctUnconstrainedHardInstance k z ε (c * baselineRate k ε) :=
  CapacitatedCoresets.lemma11_5_complete
