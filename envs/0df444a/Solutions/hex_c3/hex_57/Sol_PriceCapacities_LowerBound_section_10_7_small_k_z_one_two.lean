-- Prove2me | solution 1 for PriceCapacities.LowerBound.section_10_7_small_k_z_one_two
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T16:03:03.226487+00:00
-- url     : https://prove2.me/submissions/1f912eb6-9f9c-4a09-a1c7-7a25f0110a16

import Definitions.hex_be.hex_d8.Def_PriceCapacities_LowerBound_CapacitatedCoreset

namespace SmallPowerBasisProof

section

noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u

structure WeightedPointSet (X : Type u) where
  weight : X →₀ ℝ
  nonneg : ∀ x, 0 ≤ weight x

namespace WeightedPointSet

variable {X : Type u}

def support (P : WeightedPointSet X) : Finset X := P.weight.support

def supportSize (P : WeightedPointSet X) : ℕ := P.support.card

def sum (P : WeightedPointSet X) (f : X → ℝ) : ℝ :=
  ∑ x ∈ P.support, P.weight x * f x

def mass (P : WeightedPointSet X) : ℝ := P.sum (fun _ => 1)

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

@[simp] theorem sum_const (P : WeightedPointSet X) (c : ℝ) :
    P.sum (fun _ => c) = P.mass * c := by
  simp [sum, ← Finset.sum_mul]

theorem weight_le_mass (P : WeightedPointSet X) (x : X) :
    P.weight x ≤ P.mass := by
  classical
  by_cases hx : x ∈ P.support
  · rw [mass_eq_sum]
    exact Finset.single_le_sum (fun y _ => P.nonneg y) hx
  · rw [(P.weight_eq_zero x).2 hx]
    exact P.mass_nonneg

theorem weight_zero_of_mass_zero (P : WeightedPointSet X) (h : P.mass = 0) (x : X) :
    P.weight x = 0 := by
  have := P.weight_le_mass x
  have := P.nonneg x
  linarith

/-- The distinct, unit-weight input convention used in Theorem 10.1. -/
def ofFinset (s : Finset X) : WeightedPointSet X := by
  classical
  refine ⟨Finsupp.onFinset s (fun x => if x ∈ s then 1 else 0) ?_, ?_⟩
  · intro x hx
    by_contra hn
    simp [hn] at hx
  · intro x
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> norm_num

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

/-- Coordinates on R^d. Costs use the explicit L2 formula in `squaredDistance`,
never the default function-space (supremum) metric. -/
abbrev Euclidean (d : ℕ) := Fin d → ℝ

def dot {I : Type*} [Fintype I] (x y : I → ℝ) : ℝ := ∑ i, x i * y i

def normSq {I : Type*} [Fintype I] (x : I → ℝ) : ℝ := dot x x

def squaredDistance {I : Type*} [Fintype I] (x y : I → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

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

variable {I : Type*} [Fintype I]

theorem dot_comm (x y : I → ℝ) : dot x y = dot y x := by
  simp [dot, mul_comm]

theorem dot_add_right (x y z : I → ℝ) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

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

def average {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card A : ℝ)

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

/-- A finite minimum. Its value at an empty index type is irrelevant to queries. -/
def finiteMin {I : Type*} [Fintype I] (f : I → ℝ) : ℝ := sInf (Set.range f)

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

def FeasibleLoad {k : ℕ} (n : ℝ) (h : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ h i) ∧ ∑ i, h i = n

structure Assignment (P : WeightedPointSet X) {k : ℕ} (h : Fin k → ℝ) where
  entry : P.support → Fin k → ℝ
  nonneg : ∀ x i, 0 ≤ entry x i
  row_sum : ∀ x, ∑ i, entry x i = P.weight x
  col_sum : ∀ i, ∑ x, entry x i = h i

namespace Assignment

variable {P : WeightedPointSet X} {k : ℕ} {h : Fin k → ℝ}

def cost (a : Assignment P h) (c : X → Fin k → ℝ) : ℝ :=
  ∑ x, ∑ i, a.entry x i * c x i

theorem cost_nonneg (a : Assignment P h) {c : X → Fin k → ℝ}
    (hc : ∀ x i, 0 ≤ c x i) : 0 ≤ a.cost c := by
  exact Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (a.nonneg x i) (hc x i)

theorem loads_feasible (a : Assignment P h) : FeasibleLoad P.mass h := by
  constructor
  · intro i
    rw [← a.col_sum i]
    exact Finset.sum_nonneg fun x _ => a.nonneg x i
  · simp_rw [← a.col_sum]
    rw [Finset.sum_comm]
    simp_rw [a.row_sum]
    simp [WeightedPointSet.mass_eq_sum, Finset.sum_attach]

end Assignment

theorem assignment_exists (P : WeightedPointSet X) {k : ℕ} {h : Fin k → ℝ}
    (hh : FeasibleLoad P.mass h) : Nonempty (Assignment P h) := by
  classical
  by_cases hn : P.mass = 0
  · have hw (x : P.support) : P.weight x = 0 := P.weight_zero_of_mass_zero hn x
    have hhz (i : Fin k) : h i = 0 := by
      have hle : h i ≤ ∑ j, h j :=
        Finset.single_le_sum (fun j _ => hh.1 j) (Finset.mem_univ i)
      rw [hh.2, hn] at hle
      exact le_antisymm hle (hh.1 i)
    exact ⟨{
      entry := fun _ _ => 0
      nonneg := by intros; exact le_rfl
      row_sum := by intro x; simp [hw x]
      col_sum := by intro i; simp [hhz i] }⟩
  · have hnpos : 0 < P.mass := lt_of_le_of_ne P.mass_nonneg (Ne.symm hn)
    refine ⟨{
      entry := fun x i => P.weight x * h i / P.mass
      nonneg := fun x i => div_nonneg (mul_nonneg (P.nonneg x) (hh.1 i)) P.mass_nonneg
      row_sum := ?_
      col_sum := ?_ }⟩
    · intro x
      rw [← Finset.sum_div, ← Finset.mul_sum, hh.2]
      exact mul_div_cancel_right₀ _ hn
    · intro i
      rw [← Finset.sum_div, ← Finset.sum_mul]
      have hmass : (∑ x : P.support, P.weight x) = P.mass := by
        simp [WeightedPointSet.mass_eq_sum, Finset.sum_attach]
      rw [hmass]
      exact mul_div_cancel_left₀ _ hn

/-- The exact-load transportation objective, for an arbitrary nonnegative cost matrix. -/
def transportCost (P : WeightedPointSet X) {k : ℕ}
    (c : X → Fin k → ℝ) (h : Fin k → ℝ) : ℝ :=
  sInf (Set.range (fun a : Assignment P h => a.cost c))

theorem transportCost_le_assignment (P : WeightedPointSet X) {k : ℕ}
    {h : Fin k → ℝ} {c : X → Fin k → ℝ} (hc : ∀ x i, 0 ≤ c x i)
    (a : Assignment P h) : transportCost P c h ≤ a.cost c := by
  apply csInf_le
  · exact ⟨0, by rintro r ⟨b, rfl⟩; exact b.cost_nonneg hc⟩
  · exact ⟨a, rfl⟩

theorem le_transportCost (P : WeightedPointSet X) {k : ℕ}
    {h : Fin k → ℝ} (hh : FeasibleLoad P.mass h) (c : X → Fin k → ℝ)
    {r : ℝ} (hr : ∀ a : Assignment P h, r ≤ a.cost c) :
    r ≤ transportCost P c h := by
  letI := assignment_exists P hh
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨a, rfl⟩
  exact hr a

/-- Real exponents cover Section 11; integer z is imposed only in Theorem 10.1. -/
def euclideanDistance {d : ℕ} (x y : Euclidean d) : ℝ :=
  Real.sqrt (squaredDistance x y)

def euclideanCost {d k : ℕ} (z : ℝ) (C : Fin k → Euclidean d)
    (x : Euclidean d) (i : Fin k) : ℝ := euclideanDistance x (C i) ^ z

theorem euclideanCost_nonneg {d k : ℕ} (z : ℝ) (C : Fin k → Euclidean d)
    (x : Euclidean d) (i : Fin k) : 0 ≤ euclideanCost z C x i :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

def capacitatedCost {d k : ℕ} (P : WeightedPointSet (Euclidean d)) (z : ℝ)
    (C : Fin k → Euclidean d) (h : Fin k → ℝ) : ℝ :=
  transportCost P (euclideanCost z C) h

def ordinaryCost (P : WeightedPointSet X) {k : ℕ} (c : X → Fin k → ℝ) : ℝ :=
  P.sum (fun x => finiteMin (c x))

def unconstrainedCost {d k : ℕ} (P : WeightedPointSet (Euclidean d)) (z : ℝ)
    (C : Fin k → Euclidean d) : ℝ := ordinaryCost P (euclideanCost z C)

def IsCapacitatedCoreset {d : ℕ} (P Q : WeightedPointSet (Euclidean d))
    (k : ℕ) (z ε : ℝ) : Prop :=
  Q.mass = P.mass ∧ ∀ m, 0 < m → m ≤ k → ∀ C : Fin m → Euclidean d,
    ∀ h : Fin m → ℝ, FeasibleLoad P.mass h →
      |capacitatedCost Q z C h - capacitatedCost P z C h| ≤
        ε * capacitatedCost P z C h

def IsUnconstrainedCoreset {d : ℕ} (P Q : WeightedPointSet (Euclidean d))
    (k : ℕ) (z ε : ℝ) : Prop :=
  ∀ m, 0 < m → m ≤ k → ∀ C : Fin m → Euclidean d,
    |unconstrainedCost Q z C - unconstrainedCost P z C| ≤
      ε * unconstrainedCost P z C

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

def inducedLoads (P : WeightedPointSet X) (choose : X → Fin k) : Fin k → ℝ :=
  fun i => ∑ x : P.support, if choose x = i then P.weight x else 0

def deterministicAssignment (P : WeightedPointSet X) (choose : X → Fin k) :
    Assignment P (inducedLoads P choose) where
  entry := fun x i => if choose x = i then P.weight x else 0
  nonneg := by
    intro x i
    split_ifs
    · exact P.nonneg x
    · exact le_rfl
  row_sum := by intro x; simp
  col_sum := by intro i; rfl

theorem deterministicAssignment_cost (P : WeightedPointSet X) (choose : X → Fin k)
    (c : X → Fin k → ℝ) :
    (deterministicAssignment P choose).cost c = P.sum (fun x => c x (choose x)) := by
  unfold Assignment.cost
  calc
    (∑ x : P.support, ∑ i, (deterministicAssignment P choose).entry x i * c x i) =
        ∑ x : P.support, P.weight x * c x (choose x) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [deterministicAssignment, ite_mul]
    _ = _ := Finset.sum_coe_sort P.support (fun x => P.weight x * c x (choose x))

theorem ordinary_le_assignment (P : WeightedPointSet X) (c : X → Fin k → ℝ)
    {h : Fin k → ℝ} (a : Assignment P h) : ordinaryCost P c ≤ a.cost c := by
  calc
    ordinaryCost P c = ∑ x : P.support, P.weight x * finiteMin (c x) := by
      exact (Finset.sum_coe_sort P.support (fun x => P.weight x * finiteMin (c x))).symm
    _ ≤ ∑ x : P.support, ∑ i, a.entry x i * c x i := by
      apply Finset.sum_le_sum
      intro x hx
      calc
        P.weight x * finiteMin (c x) = ∑ i, a.entry x i * finiteMin (c x) := by
          rw [← Finset.sum_mul, a.row_sum]
        _ ≤ ∑ i, a.entry x i * c x i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (finiteMin_le _ i) (a.nonneg x i)
    _ = a.cost c := rfl

theorem ordinary_le_transport (P : WeightedPointSet X) (c : X → Fin k → ℝ)
    {h : Fin k → ℝ} (hh : FeasibleLoad P.mass h) :
    ordinaryCost P c ≤ transportCost P c h :=
  le_transportCost P hh c (ordinary_le_assignment P c)

def minimizingChoice [Nonempty (Fin k)] (c : X → Fin k → ℝ) (x : X) : Fin k :=
  Classical.choose (finiteMin_attained (c x))

theorem minimizingChoice_spec [Nonempty (Fin k)] (c : X → Fin k → ℝ) (x : X) :
    c x (minimizingChoice c x) = finiteMin (c x) :=
  Classical.choose_spec (finiteMin_attained (c x))

theorem exists_minimizing_assignment [Nonempty (Fin k)]
    (P : WeightedPointSet X) (c : X → Fin k → ℝ) :
    ∃ h : Fin k → ℝ, ∃ a : Assignment P h,
      FeasibleLoad P.mass h ∧ a.cost c = ordinaryCost P c := by
  let a := deterministicAssignment P (minimizingChoice c)
  refine ⟨inducedLoads P (minimizingChoice c), a, a.loads_feasible, ?_⟩
  rw [deterministicAssignment_cost]
  apply Finset.sum_congr rfl
  intro x hx
  exact congrArg (fun v => P.weight x * v) (minimizingChoice_spec c x)

/-- The ordinary cost is attained at the load vector of a nearest-center assignment. -/
theorem ordinaryCost_eq_min_load [Nonempty (Fin k)] (P : WeightedPointSet X)
    (c : X → Fin k → ℝ) (hc : ∀ x i, 0 ≤ c x i) :
    ∃ h, FeasibleLoad P.mass h ∧ transportCost P c h = ordinaryCost P c := by
  obtain ⟨h, a, hh, ha⟩ := exists_minimizing_assignment P c
  refine ⟨h, hh, le_antisymm ?_ (ordinary_le_transport P c hh)⟩
  exact (transportCost_le_assignment P hc a).trans_eq ha

/-- Exact-load coresets preserve ordinary clustering after minimizing over loads. -/
theorem capacitated_implies_unconstrained {d : ℕ}
    {P Q : WeightedPointSet (Euclidean d)} {K : ℕ} {z ε : ℝ}
    (hε : ε ≤ 1) (hcore : IsCapacitatedCoreset P Q K z ε) :
    IsUnconstrainedCoreset P Q K z ε := by
  intro m hm hmK C
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let c := euclideanCost z C
  have hc : ∀ x i, 0 ≤ c x i := euclideanCost_nonneg z C
  obtain ⟨hP, hhP, hPcost⟩ := ordinaryCost_eq_min_load P c hc
  obtain ⟨hQ, hhQ, hQcost⟩ := ordinaryCost_eq_min_load Q c hc
  have hhP' : FeasibleLoad Q.mass hP := by rw [hcore.1]; exact hhP
  have hhQ' : FeasibleLoad P.mass hQ := by rw [← hcore.1]; exact hhQ
  have hpresP := hcore.2 m hm hmK C hP hhP
  have hpresQ := hcore.2 m hm hmK C hQ hhQ'
  change |transportCost Q c hP - transportCost P c hP| ≤ ε * transportCost P c hP at hpresP
  change |transportCost Q c hQ - transportCost P c hQ| ≤ ε * transportCost P c hQ at hpresQ
  have hupper : ordinaryCost Q c ≤ (1 + ε) * ordinaryCost P c := by
    have h₁ := ordinary_le_transport Q c hhP'
    have h₂ := (abs_le.mp hpresP).2
    rw [hPcost] at h₂
    linarith
  have hlower : (1 - ε) * ordinaryCost P c ≤ ordinaryCost Q c := by
    have h₁ := ordinary_le_transport P c hhQ'
    have h₂ := (abs_le.mp hpresQ).1
    rw [hQcost] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hε)
    linarith
  change |ordinaryCost Q c - ordinaryCost P c| ≤ ε * ordinaryCost P c
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

abbrev PatternIndex (r : ℕ) := Fin r → Bool

def cubeSign (b : Bool) : ℝ := if b then 1 else -1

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

def spike {I : Type*} [DecidableEq I] (i : I) (t : ℝ) (j : I) := if j= i then t else 0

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

theorem indexedSites_card (p : I → X) (hp : Function.Injective p) :
    (indexedSites p).card = Fintype.card I := by
  exact (Finset.card_image_of_injective _ hp).trans Finset.card_univ

theorem ofIndexed_sum (p : I → X) (hp : Function.Injective p) (f : X → ℝ) :
    (ofFinset (indexedSites p)).sum f = ∑ i, f (p i) := by
  rw [ofFinset_sum, indexedSites]
  exact Finset.sum_image (fun i _ j _ hij => hp hij)

end WeightedPointSet

variable {I : Type u} [Fintype I]

/-- Reindex an arbitrary finite orthogonal coordinate block by `Fin d`. -/
def toCoordinates (x : I → ℝ) : Euclidean (Fintype.card I) :=
  fun i => x ((Fintype.equivFin I).symm i)

theorem toCoordinates_injective : Function.Injective (@toCoordinates I _) := by
  intro x y h
  funext i
  have hi := congrFun h ((Fintype.equivFin I) i)
  simpa [toCoordinates] using hi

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
open scoped BigOperators
namespace CapacitatedCoresets
open Real

/-- The m equally spaced angles, chosen in the injectivity interval (−π,π]. -/
def regularAngle {m : ℕ} (j : Fin m) := 2*π*((j:ℝ)+1)/m-π
def regularCircle {m : ℕ} (τ : ℝ) (j : Fin m) : Fin 2 → ℝ :=
  ![τ*cos (regularAngle j), τ*sin (regularAngle j)]

theorem regularCircle_norm_sq {m : ℕ} (τ : ℝ) (j : Fin m) : normSq (regularCircle τ j) = τ^2 := by
  simp only [normSq,dot,Fin.sum_univ_two,regularCircle,Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  nlinarith only [congrArg (fun x : ℝ => τ^2*x) (sin_sq_add_cos_sq (regularAngle j))]

theorem regularCircle_injective (m : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    Function.Injective (@regularCircle m τ) := by
  intro i j hij
  have hcos := congrFun hij (0:Fin 2)
  have hsin := congrFun hij (1:Fin 2)
  change τ*cos (regularAngle i) = τ*cos (regularAngle j) at hcos
  change τ*sin (regularAngle i) = τ*sin (regularAngle j) at hsin
  have he : Complex.exp ((regularAngle i:ℂ)*Complex.I) =
      Complex.exp ((regularAngle j:ℂ)*Complex.I) := by
    simp only [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
      mul_left_cancel₀ hτ.ne' hcos,mul_left_cancel₀ hτ.ne' hsin]
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have bounds (a : Fin m) : -π < regularAngle a ∧ regularAngle a ≤ π := by
    have ha : (a:ℝ)+1 ≤ m := by exact_mod_cast a.isLt
    unfold regularAngle
    constructor
    · have h : 0 < 2*π*((a:ℝ)+1)/m := by positivity
      linarith
    · have h := (div_le_iff₀ hm).2 (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*π))
      linarith
  have hb (a : Fin m) : (((regularAngle a:ℂ)*Complex.I)).im = regularAngle a := by simp
  have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa only [hb] using (bounds i).1)
    (by simpa only [hb] using (bounds i).2) (by simpa only [hb] using (bounds j).1)
    (by simpa only [hb] using (bounds j).2) he
  have hh := congrArg Complex.im h
  rw [hb,hb] at hh
  unfold regularAngle at hh
  have hcast : (i:ℝ) = (j:ℝ) := by
    field_simp at hh
    nlinarith [Real.pi_pos]
  exact Fin.ext (by exact_mod_cast hcast)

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

/-- Fewer than d homogeneous inner-product constraints leave a unit vector. -/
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

theorem euclideanDistance_comm {d : ℕ} (x y : Euclidean d) :
    euclideanDistance x y = euclideanDistance y x := by
  simp only [euclideanDistance_eq_dist, dist_comm]

theorem euclideanDistance_triangle {d : ℕ} (x y z : Euclidean d) :
    euclideanDistance x z ≤ euclideanDistance x y + euclideanDistance y z := by
  simp only [euclideanDistance_eq_dist]
  exact dist_triangle _ _ _

end CapacitatedCoresets
end
end

section

noncomputable section

namespace CapacitatedCoresets

def logScale (k : ℕ) (ε : ℝ) : ℝ := 1 + Real.log ((k : ℝ) / ε)

theorem logScale_eq_paper (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    logScale k ε = Real.log (Real.exp 1 * k / ε) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hε' : ε ≠ 0 := ne_of_gt hε
  rw [show Real.exp 1 * k / ε = Real.exp 1 * ((k : ℝ) / ε) by ring]
  rw [Real.log_mul (Real.exp_ne_zero _) (div_ne_zero hk' hε'), Real.log_exp]
  rfl

/-- The distinct unweighted, exact-mass conclusion of Theorem 10.1. -/
def CapacitatedHardInstance (k : ℕ) (z ε bound : ℝ) : Prop :=
  ∃ d : ℕ, ∃ P : Finset (Euclidean d),
    (k : ℝ) / ε ≤ (P.card : ℝ) ∧
    ∀ Q : WeightedPointSet (Euclidean d),
      IsCapacitatedCoreset (WeightedPointSet.ofFinset P) Q k z ε →
        bound ≤ (Q.supportSize : ℝ)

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

/-- A normalized sign sum before division by the square root of the dimension. -/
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
/-- A family of orthonormal vectors in the joint nullspace of the coreset
representatives, constructed by successively imposing one extra constraint. -/
theorem null_orthonormal_family {I : Type*} [Fintype I] {d : ℕ} (x : I → Euclidean d) (n : ℕ)
    (h : Fintype.card I+n≤ d) :
    ∃ v : Fin n → Euclidean d, (∀ i j, dot (v i) (v j) = if i= j then 1 else 0) ∧
      ∀ i a, dot (v i) (x a)=0 := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨v,hv,hx⟩ := ih (by omega)
    let X : I ⊕ Fin n → Euclidean d := Sum.elim x v
    obtain ⟨e,he,horth⟩ := exists_unit_orthogonal X (by simpa using (show Fintype.card I+n< d by omega))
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

/-- The sign-vector second moment in a nullspace of dimension n gives a
unit vector whose l1 norm is at least sqrt n. -/
theorem null_direction_l1 {I : Type*} [Fintype I] {d n : ℕ} (x : I → Euclidean d) (hn : 0< n)
    (h : Fintype.card I+n≤ d) :
    ∃ v : Euclidean d, normSq v=1 ∧ (∀ a, dot v (x a)=0) ∧ sqrt n ≤ ∑ i, |v i| := by
  obtain ⟨u,hu,hux⟩ := null_orthonormal_family x n h
  let σ (b : PatternIndex d) (i : Fin d) := cubeSign (b i)
  let w (b : PatternIndex d) (j : Fin n) := dot (σ b) (u j)
  have hmoment j : average (fun b => (w b j)^2)=1 := by
    have hh := sign_sum_second_moment d 0 (u j)
    change average (fun b => (0+dot (σ b) (u j))^2)=0^2+normSq (u j) at hh
    simpa only [w,zero_add,zero_pow (by decide : 2≠0),normSq,hu,ite_true,if_pos rfl] using hh
  obtain ⟨b,hb⟩ := exists_ge_average (fun b => ∑ j, (w b j)^2)
  rw [average_sum] at hb
  simp only [hmoment,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hb
  let y (i : Fin d) := ∑ j, w b j*u j i
  have hy (j : Fin n) : dot y (u j)= w b j := by
    rw [show dot y (u j)=∑ l, w b l*dot (u l) (u j) from dot_finite_combination u (w b) _]
    simp [hu,mul_ite]
  have hyNorm : normSq y=∑ j, (w b j)^2 := by
    change dot y y=_
    rw [show dot y y=∑ j, w b j*dot (u j) y from dot_finite_combination u (w b) y]
    simp_rw [dot_comm _ y,hy,sq]
  have hyσ : dot y (σ b)= normSq y := by
    rw [hyNorm,show dot y (σ b)=∑ j, w b j*dot (u j) (σ b) from dot_finite_combination u (w b) _]
    simp only [w,sq,dot_comm (σ b)]
  let R := sqrt (normSq y)
  have hp : 0< normSq y := by rw [hyNorm]; exact (by exact_mod_cast hn : (0:ℝ)< n).trans_le hb
  have hR : 0< R := sqrt_pos.mpr hp
  have hR' : R^2= normSq y := sq_sqrt hp.le
  let v := (1/R) • y
  have hv : normSq v=1 := by rw [show normSq v=(1/R)^2*normSq y from normSq_smul _ _,← hR']; field_simp
  refine ⟨v,hv,?_,?_⟩
  · intro a
    rw [show dot v (x a)=1/R*dot y (x a) from dot_smul_left _ _ _,
      show dot y (x a)=∑ j, w b j*dot (u j) (x a) from dot_finite_combination u (w b) _]
    simp [hux]
  · have h₁ : sqrt n ≤ R := sqrt_le_sqrt (hb.trans_eq hyNorm.symm)
    have h₂ : dot v (σ b)= R := by
      rw [show dot v (σ b)=1/R*dot y (σ b) from dot_smul_left _ _ _,hyσ,← hR']
      field_simp
    apply h₁.trans (h₂.ge.trans _)
    apply sum_le_sum
    intro i _
    cases h : b i <;> simp [σ,cubeSign,h,neg_le_abs,le_abs_self]

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Real Finset

theorem CapacitatedHardInstance.mono {k : ℕ} {z ε b B : ℝ}
    (h : CapacitatedHardInstance k z ε B) (hb : b≤ B) : CapacitatedHardInstance k z ε b := by
  obtain ⟨d,P,hP,hQ⟩ := h
  exact ⟨d,P,hP,fun Q hc => hb.trans (hQ Q hc)⟩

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

theorem Assignment.column_lower_bound {P : WeightedPointSet X} {h : Fin k → ℝ}
    (a : Assignment P h) (c : X → Fin k → ℝ) (lower : Fin k → ℝ)
    (hlower : ∀ x : P.support, ∀ i, lower i ≤ c x i) :
    (∑ i, h i * lower i) ≤ a.cost c := by
  calc
    (∑ i, h i * lower i) = ∑ i, ∑ x : P.support, a.entry x i * lower i := by
      simp_rw [← a.col_sum, Finset.sum_mul]
    _ = ∑ x : P.support, ∑ i, a.entry x i * lower i := Finset.sum_comm
    _ ≤ a.cost c := by
      apply Finset.sum_le_sum
      intro x hx
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hlower x i) (a.nonneg x i)

theorem transportCost_column_lower_bound (P : WeightedPointSet X)
    (c : X → Fin k → ℝ) (h lower : Fin k → ℝ) (hh : FeasibleLoad P.mass h)
    (hlower : ∀ x : P.support, ∀ i, lower i ≤ c x i) :
    (∑ i, h i * lower i) ≤ transportCost P c h :=
  le_transportCost P hh c (fun a => a.column_lower_bound c lower hlower)

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real
/-- The loads induced by a deterministic assignment, now for arbitrary
locations and any power. Every entry in a column pays its stated lower cost. -/
theorem prescribed_column_test {I : Type*} [Fintype I] {d k : ℕ} [NeZero k]
    (p : I → Euclidean d) (hp : Function.Injective p) (Q : WeightedPointSet (Euclidean d))
    {z ε : ℝ} (he : 0≤ε)
    (hc : IsCapacitatedCoreset (WeightedPointSet.ofFinset (WeightedPointSet.indexedSites p)) Q k z ε)
    (C : Fin k → Euclidean d) (j : I → Fin k) (lower : Fin k → ℝ)
    (hlower : ∀ y ∈ Q.support, ∀ i, lower i ≤ euclideanCost z C y i) :
    (∑ x, lower (j x)) ≤ (1+ε)*∑ x, euclideanCost z C (p x) (j x) := by
  classical
  let P := WeightedPointSet.ofFinset (WeightedPointSet.indexedSites p)
  let choose := Function.extend p j (fun _ => (0:Fin k))
  have hj x : choose (p x)= j x := hp.extend_apply _ _ x
  let h := inducedLoads P choose
  let a := deterministicAssignment P choose
  have hP : FeasibleLoad P.mass h := a.loads_feasible
  have hQ : FeasibleLoad Q.mass h := hc.1 ▸ hP
  have hcolumn : (∑ x, lower (j x)) = ∑ i, h i*lower i := by
    calc
      _ = P.sum (fun y => lower (choose y)) := by rw [WeightedPointSet.ofIndexed_sum p hp]; simp only [hj]
      _ = a.cost (fun _ i => lower i) := (deterministicAssignment_cost P choose _).symm
      _ = _ := by
        unfold Assignment.cost
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← sum_mul,a.col_sum]
  have hlo : (∑ x, lower (j x)) ≤ capacitatedCost Q z C h :=
    hcolumn.trans_le (transportCost_column_lower_bound Q _ _ _ hQ (fun y i => hlower y y.property i))
  have hhi : capacitatedCost P z C h ≤ ∑ x, euclideanCost z C (p x) (j x) := by
    apply (transportCost_le_assignment P (euclideanCost_nonneg z C) a).trans_eq
    rw [deterministicAssignment_cost,WeightedPointSet.ofIndexed_sum p hp]
    simp only [hj]
  have hquery := (abs_le.mp (hc.2 k (Nat.pos_of_ne_zero (NeZero.ne k)) le_rfl C h hP)).2
  linarith only [hlo,hquery,mul_le_mul_of_nonneg_left hhi (by linarith : 0≤1+ε)]

/-- Fewer than k representatives leave one of k disjoint unit balls empty.
The separated centers and the balls are fixed before the coreset. -/
theorem empty_unit_ball {d k : ℕ} (C : Fin k → Euclidean d)
    (hsep : ∀ i j, i≠j → 2≤ euclideanDistance (C i) (C j))
    (Q : WeightedPointSet (Euclidean d)) (hs : Q.supportSize< k) :
    ∃ i, ∀ y ∈ Q.support, 1≤ euclideanDistance y (C i) := by
  classical
  by_contra! h
  choose y hy hd using h
  let f (i : Fin k) : Q.support := ⟨y i,hy i⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hn
    have hev : y i= y j := congrArg Subtype.val hij
    have htri := euclideanDistance_triangle (C i) (y i) (C j)
    rw [euclideanDistance_comm (C i) (y i),hev] at htri
    linarith only [hsep i j hn,hd i,hd j,htri,show euclideanDistance (y j) (C i)<1 by simpa [hev] using hd i]
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin,Fintype.card_coe] at hcard
  exact hs.not_ge hcard

def elementaryCenter {k : ℕ} (i : Fin k) : Fin k ⊕ Fin 2 → ℝ := Sum.elim (spike i 4) 0
def elementarySite {k m : ℕ} (τ : ℝ) (v : Fin k × Fin m) : Fin k ⊕ Fin 2 → ℝ :=
  Sum.elim (spike v.1 4) (regularCircle τ v.2)

theorem elementary_site_injective {k m : ℕ} (τ : ℝ) (hτ : 0<τ) :
    Function.Injective (@elementarySite k m τ) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have hij : i= j := by
    by_contra hn
    have h := congrFun he (.inl i)
    norm_num [elementarySite,spike,hn] at h
  refine Prod.ext hij (regularCircle_injective m τ hτ ?_)
  exact funext (fun l => congrFun he (.inr l))

theorem elementary_site_radius {k m : ℕ} (τ : ℝ) (hτ : 0≤τ) (v : Fin k × Fin m) :
    euclideanDistance (toCoordinates (elementarySite τ v)) (toCoordinates (elementaryCenter v.1)) = τ := by
  unfold euclideanDistance
  rw [squaredDistance_toCoordinates]
  have h : squaredDistance (elementarySite τ v) (elementaryCenter v.1)=τ^2 := by
    simp [squaredDistance,elementarySite,elementaryCenter,Fintype.sum_sum_type]
    simpa only [normSq,dot,pow_two,Fin.sum_univ_two] using regularCircle_norm_sq τ v.2
  rw [h,Real.sqrt_sq hτ]

theorem elementary_center_separation {k : ℕ} (i j : Fin k) (hn : i≠j) :
    2 ≤ euclideanDistance (toCoordinates (elementaryCenter i)) (toCoordinates (elementaryCenter j)) := by
  unfold euclideanDistance
  rw [squaredDistance_toCoordinates]
  have h := single_le_sum (f:=fun u => (elementaryCenter i u-elementaryCenter j u)^2)
    (fun u (_ : u ∈ univ) => sq_nonneg _) (mem_univ (.inl i))
  change _ ≤ squaredDistance (elementaryCenter i) (elementaryCenter j) at h
  simp only [elementaryCenter,Sum.elim_inl,spike,if_pos rfl,if_neg hn,sub_zero] at h
  change (if True then (4:ℝ) else 0)^2 ≤ squaredDistance (elementaryCenter i) (elementaryCenter j) at h
  norm_num at h
  exact (Real.le_sqrt (by norm_num) (squaredDistance_nonneg _ _)).2 (by linarith)

theorem elementary_capacitated_instance (k z : ℕ) (hk : 1≤ k) (hz : 1≤ z) (ε : ℝ) (he : 0<ε) (he₁ : ε<1) :
    CapacitatedHardInstance k z ε k := by
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hk₀ : (0:ℝ)< k := by exact_mod_cast hk
  have hz₀ : (0:ℝ)< z := by exact_mod_cast hz
  let m := ⌈1/ε⌉₊
  have hm : (1/ε)≤(m:ℝ) := Nat.le_ceil _
  have hm₀ : (0:ℝ)< m := (by positivity : (0:ℝ)<1/ε).trans_le hm
  let τ := (4*(k:ℝ))^(-(1/(z:ℝ)))
  have hτ : 0<τ := Real.rpow_pos_of_pos (by positivity) _
  have hpow : τ^(z:ℝ)=1/(4*k) := by
    dsimp only [τ]
    rw [← Real.rpow_mul (by positivity),show -(1/(z:ℝ))*(z:ℝ)=-1 by field_simp,Real.rpow_neg_one,one_div]
  let p (v : Fin k × Fin m) := toCoordinates (elementarySite τ v)
  let C (i : Fin k) := toCoordinates (elementaryCenter i)
  have hp : Function.Injective p := toCoordinates_injective.comp (elementary_site_injective τ hτ)
  let P := WeightedPointSet.indexedSites p
  have hn : P.card= k*m := (WeightedPointSet.indexedSites_card p hp).trans (by simp)
  have hl : (k:ℝ)/ε ≤ P.card := by
    rw [hn,Nat.cast_mul]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hm hk₀.le
  refine ⟨_,P,hl,?_⟩
  intro Q hcore
  by_contra! hsmall
  have hs : Q.supportSize< k := by exact_mod_cast hsmall
  obtain ⟨i,hempty⟩ := empty_unit_ball C elementary_center_separation Q hs
  let low (j : Fin k) : ℝ := if j= i then 1 else 0
  have hlow y (hy : y ∈ Q.support) (j : Fin k) : low j ≤ euclideanCost z C y j := by
    by_cases hh : j= i
    · subst j
      exact (if_pos rfl : low i=1).le.trans (Real.one_le_rpow (hempty y hy) hz₀.le)
    · simpa [low,hh] using euclideanCost_nonneg (z:ℝ) C y j
  have h := prescribed_column_test p hp Q he.le hcore C Prod.fst low hlow
  have hcost (v : Fin k × Fin m) : euclideanCost z C (p v) v.1 = 1/(4*k) := by
    change euclideanDistance (toCoordinates _) (toCoordinates _)^(z:ℝ)=_
    rw [elementary_site_radius τ hτ.le v,hpow]
  simp only [hcost,Finset.sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at h
  have hmass : (∑ v : Fin k × Fin m, low v.1)=(m:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [low,mul_ite]
  rw [hmass] at h
  have hcan : (k:ℝ)*m*(1/(4*k))=(m:ℝ)/4 := by field_simp
  rw [hcan] at h
  nlinarith only [h,mul_lt_mul_of_pos_right he₁ hm₀,hm₀]
end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Real Finset

/-- Contrast at a basis vector for the two opposite unit centers. -/
theorem basis_cost_contrast {x u v : ℝ} (hu : 0≤ u) (hv : 0≤ v)
    (hu₂ : u^2=2-2*x) (hv₂ : v^2=2+2*x) (z : ℕ) (hz : z=1 ∨ z=2) :
    u^z≤4 ∧ v^z≤4 ∧ |x| ≤ u^z+v^z-2*min (u^z) (v^z) := by
  have hu₁ : u≤2 := by nlinarith only [hu₂,hv₂,sq_nonneg v,hu]
  have hv₁ : v≤2 := by nlinarith only [hv₂,hu₂,sq_nonneg u,hv]
  obtain rfl|rfl := hz
  · simp only [pow_one]
    refine ⟨by linarith,by linarith,?_⟩
    rcases le_total u v with h|h
    · rw [min_eq_left h,abs_of_nonneg (by nlinarith only [hu₂,hv₂,mul_nonneg (sub_nonneg.mpr h) (add_nonneg hv hu)] : 0≤ x)]
      nlinarith only [hu₂,hv₂,mul_nonneg (sub_nonneg.mpr h) (show 0≤4-(u+v) by linarith)]
    · rw [min_eq_right h,abs_of_nonpos (by nlinarith only [hu₂,hv₂,mul_nonneg (sub_nonneg.mpr h) (add_nonneg hu hv)] : x≤0)]
      nlinarith only [hu₂,hv₂,mul_nonneg (sub_nonneg.mpr h) (show 0≤4-(u+v) by linarith)]
  · refine ⟨by nlinarith only [hu₁,hu,sq_nonneg v,hu₂,hv₂],by nlinarith only [hv₁,hv,sq_nonneg u,hu₂,hv₂],?_⟩
    by_cases hx : 0≤ x
    · rw [abs_of_nonneg hx,min_eq_left (by linarith only [hu₂,hv₂,hx])]; linarith only [hu₂,hv₂,hx]
    · rw [abs_of_neg (lt_of_not_ge hx),min_eq_right (by linarith only [hu₂,hv₂,lt_of_not_ge hx])]; linarith only [hu₂,hv₂,lt_of_not_ge hx]

/-- The two relevant types of unconstrained query on a unit direction. -/
theorem basis_pair_queries {d k z : ℕ} (hk : 2≤ k) {ε : ℝ} {P Q : WeightedPointSet (Euclidean d)}
    (hc : IsUnconstrainedCoreset P Q k z ε) (u v : Euclidean d) :
    let f := fun x => euclideanDistance x u ^ z
    let g := fun x => euclideanDistance x v ^ z
    |Q.sum f-P.sum f|≤ε*P.sum f ∧
    |Q.sum g-P.sum g|≤ε*P.sum g ∧
    |Q.sum (fun x => min (f x) (g x))-P.sum (fun x => min (f x) (g x))|≤ε*P.sum (fun x => min (f x) (g x)) := by
  intro f g
  have hsingle (a : Euclidean d) :
      |Q.sum (fun x => euclideanDistance x a^z)-P.sum (fun x => euclideanDistance x a^z)| ≤
        ε*P.sum (fun x => euclideanDistance x a^z) := by
    let C : Fin 1 → Euclidean d := fun _ => a
    have hm x : finiteMin (euclideanCost (z:ℝ) C x)= euclideanDistance x a^z := by
      rw [← Real.rpow_natCast]
      exact le_antisymm (finiteMin_le _ 0) (le_finiteMin _ _ (fun _ => le_rfl))
    simpa only [unconstrainedCost,ordinaryCost,hm] using hc 1 (by decide) (by omega) C
  refine ⟨hsingle u,hsingle v,?_⟩
  let C (i : Fin 2) := if i=0 then u else v
  have hm x : finiteMin (euclideanCost (z:ℝ) C x)= min (f x) (g x) := by
    have hu : euclideanCost (z:ℝ) C x 0= f x := by simp [C,f,euclideanCost]
    have hv : euclideanCost (z:ℝ) C x 1= g x := by simp [C,g,euclideanCost]
    refine le_antisymm (le_min ((finiteMin_le _ 0).trans_eq hu) ((finiteMin_le _ 1).trans_eq hv)) (le_finiteMin _ _ ?_)
    intro i
    fin_cases i
    · exact (min_le_left _ _).trans_eq hu.symm
    · exact (min_le_right _ _).trans_eq hv.symm
  simpa only [unconstrainedCost,ordinaryCost,hm] using hc 2 (by decide) hk C

theorem basis_site_injective (d : ℕ) : Function.Injective (fun i : Fin d => spike i (1:ℝ)) := by
  intro i j h
  by_contra hh
  have h' := congrFun h i
  simp [spike,hh] at h'

/-- On a joint null direction the coreset cannot distinguish the two centers.
The sum of the contrasts of the unit basis vectors detects its one-norm. -/
theorem basis_contrast_bound {d k z : ℕ} (hk : 2≤ k) (hz : z=1 ∨ z=2)
    (ε : ℝ) (he : 0≤ε) (Q : WeightedPointSet (Euclidean d))
    (hc : IsUnconstrainedCoreset (WeightedPointSet.ofFinset (WeightedPointSet.indexedSites
      (fun i : Fin d => spike i (1:ℝ)))) Q k z ε)
    (v : Euclidean d) (hv : normSq v=1) (horth : ∀ q∈Q.support, dot v q=0) :
    ∑ i, |v i| ≤ 16*ε*d := by
  classical
  let p (i : Fin d) := spike i (1:ℝ)
  let P := WeightedPointSet.ofFinset (WeightedPointSet.indexedSites p)
  let f (x : Euclidean d) := euclideanDistance x v^z
  let g (x : Euclidean d) := euclideanDistance x (-v)^z
  let h (x : Euclidean d) := min (f x) (g x)
  have heq x (hx : x∈Q.support) : f x= g x := by
    change (sqrt (squaredDistance x v))^z=(sqrt (squaredDistance x (-v)))^z
    rw [squaredDistance_eq,squaredDistance_eq,dot_neg_right,normSq_neg,dot_comm x v,horth x hx]
    ring_nf
  have hQ := weighted_sum_congr Q heq
  have hQ' : Q.sum h= Q.sum f := weighted_sum_congr Q (fun x hx => min_eq_left (heq x hx).le)
  have hh := basis_pair_queries hk hc v (-v)
  change |Q.sum f-P.sum f|≤_ ∧ |Q.sum g-P.sum g|≤_ ∧ |Q.sum h-P.sum h|≤_ at hh
  have hpNorm i : normSq (p i)=1 := (spike_norm_sq i (1:ℝ)).trans (by norm_num)
  have hcoord i : dot (p i) v= v i := by rw [dot_comm,dot_spike_right]; simp
  have hsite i : f (p i)≤4 ∧ g (p i)≤4 ∧ |v i|≤ f (p i)+g (p i)-2*h (p i) := by
    apply basis_cost_contrast (euclideanDistance_nonneg _ _) (euclideanDistance_nonneg _ _) _ _ z hz
    · rw [euclideanDistance,sq_sqrt (squaredDistance_nonneg _ _),squaredDistance_eq,hpNorm,hv,hcoord]; ring
    · rw [euclideanDistance,sq_sqrt (squaredDistance_nonneg _ _),squaredDistance_eq,hpNorm,normSq_neg,hv,dot_neg_right,hcoord]; ring
  have calcP (w : Euclidean d → ℝ) : P.sum w=∑ i, w (p i) := WeightedPointSet.ofIndexed_sum p (basis_site_injective d) w
  have hupper (w : Euclidean d → ℝ) (hw : ∀ i, w (p i)≤4) : P.sum w≤4*d := by
    rw [calcP]
    simpa [mul_comm] using sum_le_sum (fun i (_ : i∈(univ : Finset (Fin d))) => hw i)
  have hf := hupper f (fun i => (hsite i).1)
  have hg := hupper g (fun i => (hsite i).2.1)
  have hh₁ := hupper h (fun i => (min_le_left _ _).trans (hsite i).1)
  have hgap : ∑ i, |v i| ≤ P.sum f+P.sum g-2*P.sum h := by
    simp only [calcP]
    simpa only [sum_sub_distrib,sum_add_distrib,← mul_sum] using sum_le_sum (fun i (_ : i∈(univ : Finset (Fin d))) => (hsite i).2.2)
  linarith only [hgap,hQ,hQ',(abs_le.mp hh.1).1,(abs_le.mp hh.2.1).1,(abs_le.mp hh.2.2).2,
    mul_le_mul_of_nonneg_left hf he,mul_le_mul_of_nonneg_left hg he,mul_le_mul_of_nonneg_left hh₁ he]

/-- Floor for the low-power, two- and three-center standard-basis inputs. -/
theorem basis_floor_parameters {ε : ℝ} (he : 0<ε) (hsmall : ε≤1/8192) :
    let d := ⌊1/(1024*ε^2)⌋₊
    0< d ∧ 3/ε≤(d:ℝ) ∧ 1/(2048*ε^2)≤(d:ℝ) ∧ 1024*ε^2*(d:ℝ)≤1 := by
  intro d
  let X := 1/(1024*ε^2)
  have hb : 1024*ε^2>0 := by positivity
  have hf : (d:ℝ)≤ X := Nat.floor_le (by positivity)
  have hg : X<(d:ℝ)+1 := Nat.lt_floor_add_one _
  have hs : 2≤ X := (le_div_iff₀ hb).2 (by nlinarith only [hsmall,mul_self_le_mul_self he.le hsmall])
  have hd : X/2≤ d := by linarith only [hg,hs]
  have hlow : 1/(2048*ε^2)≤ d := by convert hd using 1 <;> dsimp [X] <;> ring
  refine ⟨by exact_mod_cast (show (0:ℝ)< d by linarith),?_,hlow,?_⟩
  · apply le_trans _ hlow
    apply (div_le_div_iff₀ he (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_right hsmall he.le]
  · have h := (le_div_iff₀ hb).mp hf
    linarith only [h]

theorem basis_small_instance {k z : ℕ} (hk : 2≤ k) (hk₁ : k≤3) (hz : z=1 ∨ z=2) (ε : ℝ) (he : 0<ε) (he₁ : ε<1/4) :
    CapacitatedHardInstance k z ε ((1/(8192:ℝ)^2)*ε^(-2:ℝ)) := by
  classical
  have hz₁ : 1≤ z := by omega
  have hp : ε^(-2:ℝ)=1/ε^2 := by rw [Real.rpow_neg he.le,Real.rpow_two,one_div]
  by_cases hsmall : ε≤1/8192
  · let d := ⌊1/(1024*ε^2)⌋₊
    obtain ⟨hd,hmass,hlow,hupper⟩ := basis_floor_parameters he hsmall
    let p (i : Fin d) := spike i (1:ℝ)
    let S := WeightedPointSet.indexedSites p
    have hcard : S.card= d := (WeightedPointSet.indexedSites_card p (basis_site_injective d)).trans (Fintype.card_fin _)
    refine ⟨d,S,?_,?_⟩
    · rw [hcard]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hk₁ : (k:ℝ)≤3) he.le).trans hmass
    intro Q hc
    have hd₂ : (d:ℝ)/2 ≤ Q.supportSize := by
      by_contra! hsmallQ
      have hn : 0< d-Q.supportSize := by
        have hlt : (Q.supportSize:ℝ)< d := by linarith [show (0:ℝ)< d by exact_mod_cast hd]
        exact Nat.sub_pos_of_lt (by exact_mod_cast hlt)
      obtain ⟨v,hv,horth,hlarge⟩ := null_direction_l1 (fun q : Q.support => (q:Euclidean d)) hn
        (by rw [Fintype.card_coe]; change Q.supportSize+(d-Q.supportSize)≤ d; omega)
      have hb := hlarge.trans (basis_contrast_bound hk hz ε he.le Q (capacitated_implies_unconstrained (by linarith) hc) v hv (fun q hq => horth ⟨q,hq⟩))
      have hs := pow_le_pow_left₀ (sqrt_nonneg _) hb 2
      rw [sq_sqrt (Nat.cast_nonneg _),Nat.cast_sub (by omega : Q.supportSize≤ d)] at hs
      change 1024*ε^2*(d:ℝ)≤1 at hupper
      nlinarith only [hs,hsmallQ,mul_le_mul_of_nonneg_right hupper (Nat.cast_nonneg (α:=ℝ) d)]
    apply le_trans _ hd₂
    rw [hp]
    have hh : 1/(8192:ℝ)^2*(1/ε^2) ≤ (1/(2048*ε^2))/2 := by
      field_simp
      <;> norm_num
    linarith only [hh,hlow]
  · apply (elementary_capacitated_instance k z (by omega) hz₁ ε he (by linarith)).mono
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8192) (le_of_not_ge hsmall) 2
    rw [hp,mul_one_div]
    apply le_trans ((div_le_one (by positivity)).2 (by norm_num at hsq ⊢; exact hsq)) _
    exact_mod_cast (show 1≤ k by omega)

end CapacitatedCoresets
end
end

noncomputable section
open PriceCapacities.LowerBound
open scoped BigOperators NNReal
namespace CoresetTransfer

private theorem zeroColumn {X : Type} (P : WeightedSet X) {n : ℕ} {h : Fin n → ℝ}
    {a : X → Fin (n + 1) → ℝ} (ha : IsLoadAssignment P (Fin.cons 0 h) a)
    {x : X} (hx : x ∈ P.support) : a x 0 = 0 := by
  have H := ha.2.2 0
  have B := Finset.single_le_sum (f := fun y => a y 0) (fun y _ => ha.1 y 0) hx
  exact le_antisymm (B.trans_eq H) (ha.1 x 0)

private theorem zeroLoadCost {X : Type} [PseudoMetricSpace X] {m : ℕ} (P : WeightedSet X)
    (z : ℝ) (p : X) (C : Fin m → X) (h : Fin m → ℝ) :
    capCost z P (Fin.cons p C) (Fin.cons 0 h) = capCost z P C h := by
  classical
  unfold capCost
  congr 1
  ext v
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨fun x i => a x i.succ, ⟨fun x i => ha.1 x i.succ, ?_, fun i => ha.2.2 i.succ⟩, ?_⟩
    · intro x hx
      simpa only [Fin.sum_univ_succ, zeroColumn P ha hx, zero_add] using ha.2.1 x hx
    · apply Finset.sum_congr rfl
      intro x hx
      simp only [Fin.sum_univ_succ, zeroColumn P ha hx, zero_mul, zero_add, Fin.cons_succ]
  · rintro ⟨a,ha,rfl⟩
    refine ⟨fun x => Fin.cons 0 (a x), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x i
      exact Fin.cases (by simp) (ha.1 x) i
    · intro x hx
      simpa [Fin.sum_univ_succ] using ha.2.1 x hx
    · intro i
      exact Fin.cases (by simp) (ha.2.2) i
    · apply Finset.sum_congr rfl
      intro x hx
      simp [Fin.sum_univ_succ]

private theorem fewerCenters {X : Type} [PseudoMetricSpace X] {P Q : WeightedSet X} {z ε : ℝ}
    {k m : ℕ} (hm : m ≤ k) (hc : IsCapacitatedCoreset k z ε P Q) :
    IsCapacitatedCoreset m z ε P Q := by
  induction hm with
  | refl => exact hc
  | @step k h ih =>
    apply ih
    refine ⟨hc.1, ?_⟩
    intro C h hh
    by_cases hpos : 0 < k
    · let a := C ⟨0,hpos⟩
      have hh' : IsFeasibleLoad (totalWeight P) (Fin.cons 0 h) :=
        ⟨fun i => Fin.cases (by simp) hh.1 i, by simpa [Fin.sum_univ_succ] using hh.2⟩
      simpa only [zeroLoadCost] using hc.2 (Fin.cons a C) (Fin.cons 0 h) hh'
    · have hk : k = 0 := by omega
      subst k
      have hv (W : WeightedSet X) : capCost z W C h = 0 := by
        unfold capCost
        have hsub : {c : ℝ | ∃ a, IsLoadAssignment W h a ∧ c = assignmentCost z W C a} ⊆ {0} := by
          rintro c ⟨a,_,rfl⟩
          simp [assignmentCost]
        rcases Set.subset_singleton_iff_eq.mp hsub with H|H <;> rw [H] <;> simp
      simp [hv]

open CapacitatedCoresets (Euclidean WeightedPointSet l2Equiv)

-- Real weights on coordinate functions corresponding to a platform weighted set.
private def weights {d : ℕ} (S : WeightedSet (EuclideanSpace ℝ (Fin d))) :
    WeightedPointSet (Euclidean d) := by
  classical
  let e := l2Equiv d
  refine ⟨Finsupp.onFinset (S.support.map e.symm.toEmbedding) (fun x => (S (e x) : ℝ)) ?_, fun _ => NNReal.coe_nonneg _⟩
  intro x hx
  simpa [Finset.mem_map_equiv, Finsupp.mem_support_iff] using hx

private theorem weightAt {d : ℕ} (S : WeightedSet (EuclideanSpace ℝ (Fin d))) (x : Euclidean d) :
    (weights S).weight x = (S (l2Equiv d x) : ℝ) := rfl

private theorem carrier {d : ℕ} (S : WeightedSet (EuclideanSpace ℝ (Fin d))) :
    (weights S).support = S.support.map (l2Equiv d).symm.toEmbedding := by
  classical
  ext x
  simp [WeightedPointSet.support, Finsupp.mem_support_iff, weightAt]

private theorem sumCarrier {d : ℕ} (S : WeightedSet (EuclideanSpace ℝ (Fin d))) (f : Euclidean d → ℝ) :
    ∑ x : (weights S).support, f x = ∑ y ∈ S.support, f ((l2Equiv d).symm y) := by
  rw [Finset.sum_coe_sort,carrier,Finset.sum_map]
  rfl

private theorem mass {d : ℕ} (S : WeightedSet (EuclideanSpace ℝ (Fin d))) :
    (weights S).mass = totalWeight S := by
  simp [WeightedPointSet.mass_eq_sum, carrier, weightAt, totalWeight, wsum]

private theorem mappedInput {d : ℕ} (P : Finset (Euclidean d)) :
    weights (unweighted (P.map (l2Equiv d).toEmbedding)) = WeightedPointSet.ofFinset P := by
  classical
  have extW {X : Type} (A B : WeightedPointSet X) (h : A.weight = B.weight) : A = B := by
    cases A; cases B; congr
  apply extW
  ext x
  by_cases hx : x ∈ P <;> simp [hx, weightAt, WeightedPointSet.ofFinset_weight, unweighted, Finsupp.finset_sum_apply,
    Finsupp.single_apply]

private theorem sameCost {d m : ℕ} (S : WeightedSet (EuclideanSpace ℝ (Fin d))) (z : ℝ)
    (C : Fin m → Euclidean d) (h : Fin m → ℝ) :
    CapacitatedCoresets.capacitatedCost (weights S) z C h =
      capCost z S (fun i => l2Equiv d (C i)) h := by
  classical
  let e := l2Equiv d
  have hmem (y : EuclideanSpace ℝ (Fin d)) :
      e.symm y ∈ (weights S).support ↔ y ∈ S.support := by simp [carrier,e]
  have hsum (f : (weights S).support → ℝ) :
      ∑ x, f x = ∑ y ∈ S.support, if hy : y ∈ S.support then f ⟨e.symm y,(hmem y).mpr hy⟩ else 0 := by
    let F (x : Euclidean d) := if hx : x ∈ (weights S).support then f ⟨x,hx⟩ else 0
    calc
      _ = ∑ x : (weights S).support, F x := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [F, dif_pos x.property]
      _ = _ := by
        rw [sumCarrier]
        apply Finset.sum_congr rfl
        intro y hy
        have hx : (l2Equiv d).symm y ∈ (weights S).support := (hmem y).mpr hy
        simp only [F, dif_pos hy, dif_pos hx]
        rfl
  unfold CapacitatedCoresets.capacitatedCost CapacitatedCoresets.transportCost capCost
  congr 1
  ext v
  constructor
  · rintro ⟨a,rfl⟩
    let b (y : EuclideanSpace ℝ (Fin d)) (i : Fin m) :=
      if hy : y ∈ S.support then a.entry ⟨e.symm y,(hmem y).mpr hy⟩ i else 0
    refine ⟨b, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro y i
      dsimp [b]; split <;> first | apply a.nonneg | exact le_rfl
    · intro y hy
      simpa only [b,dif_pos hy,weightAt,e,Equiv.apply_symm_apply] using a.row_sum ⟨e.symm y,(hmem y).mpr hy⟩
    · intro i
      exact (hsum (fun x => a.entry x i)).symm.trans (a.col_sum i)
    · unfold CapacitatedCoresets.Assignment.cost assignmentCost
      dsimp only
      rw [hsum (fun x => ∑ i, a.entry x i * CapacitatedCoresets.euclideanCost z C x i)]
      apply Finset.sum_congr rfl
      intro y hy
      simp only [b,dif_pos hy,CapacitatedCoresets.euclideanCost,CapacitatedCoresets.euclideanDistance_eq_dist,e,Equiv.apply_symm_apply]
  · rintro ⟨b,hb,rfl⟩
    let a : CapacitatedCoresets.Assignment (weights S) h := {
      entry := fun x => b (e x)
      nonneg := fun x i => hb.1 _ _
      row_sum := fun x => hb.2.1 _ ((hmem (e x)).mp (by simpa using x.property))
      col_sum := fun i => by
        rw [sumCarrier S (fun x => b (e x) i)]; simpa only [e,Equiv.apply_symm_apply] using hb.2.2 i }
    refine ⟨a, ?_⟩
    unfold CapacitatedCoresets.Assignment.cost assignmentCost
    dsimp only [a]
    rw [sumCarrier S (fun x => ∑ i, b (e x) i * CapacitatedCoresets.euclideanCost z C x i)]
    simp [CapacitatedCoresets.euclideanCost,CapacitatedCoresets.euclideanDistance_eq_dist,e]

theorem hardInstance {k : ℕ} {z ε B : ℝ} (H : CapacitatedCoresets.CapacitatedHardInstance k z ε B) :
    ∃ (d : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))),
      (k : ℝ)/ε ≤ P.card ∧ ∀ Q : WeightedSet (EuclideanSpace ℝ (Fin d)),
        IsCapacitatedCoreset k z ε (unweighted P) Q → B ≤ (size Q : ℝ) := by
  classical
  obtain ⟨d,P,hsize,hard⟩ := H
  refine ⟨d,P.map (l2Equiv d).toEmbedding,by simpa using hsize,?_⟩
  intro Q hc
  have Hcore : CapacitatedCoresets.IsCapacitatedCoreset (WeightedPointSet.ofFinset P) (weights Q) k z ε := by
    rw [← mappedInput]
    refine ⟨by simpa only [mass] using hc.1, ?_⟩
    intro m hm hmk C h hh
    have hsmall := fewerCenters hmk hc
    simpa only [sameCost] using hsmall.2 (fun i => l2Equiv d (C i)) h (by simpa only [mass] using (show IsFeasibleLoad _ h from hh))
  simpa [WeightedPointSet.supportSize,carrier,size] using hard _ Hcore
end CoresetTransfer

end
end SmallPowerBasisProof

open SmallPowerBasisProof
open PriceCapacities.LowerBound

theorem solution (z : ℕ) (hz : z = 1 ∨ z = 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ,
      ∀ k : ℕ, (k = 2 ∨ k = 3) → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
        ∃ (dim : ℕ) (P : Finset (EuclideanSpace ℝ (Fin dim))),
          (k : ℝ) / ε ≤ (P.card : ℝ) ∧
          ∀ Q : WeightedSet (EuclideanSpace ℝ (Fin dim)),
            IsCapacitatedCoreset k (z : ℝ) ε (unweighted P) Q →
              c * (ε ^ 2)⁻¹ / Real.log (Real.exp 1 * k / ε) ^ L ≤ (size Q : ℝ) := by
  refine ⟨1/(8192:ℝ)^2, by positivity, 0, ?_⟩
  intro k hk ε he he'
  have H := CapacitatedCoresets.basis_small_instance (k:=k) (by omega) (by omega) hz ε he he'
  simpa only [Real.rpow_neg he.le, Real.rpow_two, pow_zero, div_one] using CoresetTransfer.hardInstance H
