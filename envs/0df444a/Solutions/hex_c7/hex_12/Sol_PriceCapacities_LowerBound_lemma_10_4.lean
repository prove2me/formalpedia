-- Prove2me | solution 1 for PriceCapacities.LowerBound.lemma_10_4
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T16:12:14.271703+00:00
-- url     : https://prove2.me/submissions/0fdef4fd-5b3e-4ff4-8b27-15c2528ffab8

import Theorems.hex_23.hex_1d.Thm_PriceCapacities_LowerBound_lemma_10_7
import Definitions.hex_be.hex_d8.Def_PriceCapacities_LowerBound_CapacitatedCoreset

namespace GridCountingProof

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

theorem sum_mono (P : WeightedPointSet X) {f g : X → ℝ}
    (h : ∀ x ∈ P.support, f x ≤ g x) : P.sum f ≤ P.sum g := by
  exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (P.nonneg x)

@[simp] theorem sum_zero (P : WeightedPointSet X) : P.sum (fun _ => 0) = 0 := by
  simp [sum]

theorem sum_sub (P : WeightedPointSet X) (f g : X → ℝ) :
    P.sum (fun x => f x - g x) = P.sum f - P.sum g := by
  simp [sum, mul_sub, Finset.sum_sub_distrib]

theorem sum_const_mul (P : WeightedPointSet X) (c : ℝ) (f : X → ℝ) :
    P.sum (fun x => c * f x) = c * P.sum f := by
  simp [sum, ← Finset.mul_sum, mul_left_comm]

@[simp] theorem sum_const (P : WeightedPointSet X) (c : ℝ) :
    P.sum (fun _ => c) = P.mass * c := by
  simp [sum, ← Finset.sum_mul]

theorem abs_sum_le (P : WeightedPointSet X) (f : X → ℝ) :
    |P.sum f| ≤ P.sum (fun x => |f x|) := by
  calc
    |P.sum f| ≤ ∑ x ∈ P.support, |P.weight x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = P.sum (fun x => |f x|) := by
      simp only [sum, abs_mul, abs_of_nonneg (P.nonneg _)]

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

@[simp] theorem ofFinset_mass (s : Finset X) : (ofFinset s).mass = (s.card : ℝ) := by
  classical
  simp [mass_eq_sum, ofFinset_weight]

theorem ofFinset_sum (s : Finset X) (f : X → ℝ) :
    (ofFinset s).sum f = ∑ x ∈ s, f x := by
  classical
  simp [sum, ofFinset_weight]

def restrict (P : WeightedPointSet X) (s : Set X) : WeightedPointSet X := by
  classical
  refine ⟨P.weight.filter (fun x => x ∈ s), ?_⟩
  intro x
  simp only [Finsupp.filter_apply]
  split_ifs
  · exact P.nonneg x
  · exact le_rfl

@[simp] theorem restrict_weight (P : WeightedPointSet X) (s : Set X) (x : X) :
    (P.restrict s).weight x = if x ∈ s then P.weight x else 0 := rfl

@[simp] theorem restrict_support (P : WeightedPointSet X) (s : Set X) :
    (P.restrict s).support = P.support.filter (fun x => x ∈ s) := rfl

theorem restrict_sum (P : WeightedPointSet X) (s : Set X) (f : X → ℝ) :
    (P.restrict s).sum f = ∑ x ∈ P.support, if x ∈ s then P.weight x * f x else 0 := by
  classical
  simp only [sum, restrict_support, Finset.sum_filter, restrict_weight, ite_mul]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hs : x ∈ s <;> simp [hs]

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

/-- A fixed linear, norm-preserving inclusion of a pattern coordinate block.
Keeping this explicit prevents a measurement theorem from accidentally
quantifying over all ambient directions. -/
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

def absProjection (θ y : I → ℝ) : ℝ := |dot θ y|

theorem absProjection_smul (θ y : I → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    absProjection θ (c • y) = c * absProjection θ y := by
  simp [absProjection, dot_smul_right, abs_mul, abs_of_nonneg hc]

def cappedDifference (F₀ F₁ Rminus : ℝ) : ℝ := max F₀ Rminus - max F₁ Rminus

/-- The cap is expressible using four legitimate priced comparisons. -/
theorem cappedDifference_four_terms (F₀ F₁ Rminus : ℝ) :
    cappedDifference F₀ F₁ Rminus =
      F₀ - F₁ - min F₀ Rminus + min F₁ Rminus := by
  have h₀ := min_add_max F₀ Rminus
  have h₁ := min_add_max F₁ Rminus
  unfold cappedDifference
  linarith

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

/-- The two selections can be made separately in every row. -/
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

/-- The row directions are shared by all columns. This is the averaging step
in Section 10.6 and the passage from (43) to cellwise average errors in (44). -/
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

/-- A real-valued cardinal partition identity, avoiding natural subtraction. -/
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

/-- Finite Markov bound. Applied to per-copy suprema after (34), this gives
the 9A/10 simultaneous good copies in Lemma 10.3. -/
theorem nine_tenths_small {A : Type*} [Fintype A] (f : A → ℝ) (r : ℝ)
    (hf : ∀ a, 0 ≤ f a) (hr : 0 < r)
    (hs : ∑ a, f a ≤ (Fintype.card A : ℝ) * r) :
    (9 : ℝ) * Fintype.card A / 10 ≤
      ((Finset.univ.filter (fun a => f a ≤ 10 * r)).card : ℝ) := by
  let bad := Finset.univ.filter (fun a => ¬ f a ≤ 10 * r)
  have hb : (bad.card : ℝ) * (10 * r) ≤ ∑ a, f a := by
    calc
      (bad.card : ℝ) * (10 * r) = ∑ _a ∈ bad, 10 * r := by simp
      _ ≤ ∑ a ∈ bad, f a := Finset.sum_le_sum fun a ha =>
        le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ha).2)
      _ ≤ ∑ a, f a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
        (fun a _ _ => hf a)
  have hc := card_filter_partition (fun a => f a ≤ 10 * r)
  change ((Finset.univ.filter (fun a => f a ≤ 10 * r)).card : ℝ) + (bad.card : ℝ) = _ at hc
  nlinarith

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

theorem cubeSign_sq (b : Bool) : cubeSign b ^ 2 = 1 := by
  cases b <;> norm_num [cubeSign]

theorem cubeSign_injective : Function.Injective cubeSign := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · norm_num [cubeSign] at hab
  · norm_num [cubeSign] at hab
  · rfl

def cubeRep (r : ℕ) (s : PatternIndex r) : Euclidean (r + 1) :=
  Fin.cases (1 / Real.sqrt (r + 1 : ℕ))
    (fun i => cubeSign (s i) / Real.sqrt (r + 1 : ℕ))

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

def projectionTarget (r : ℕ) (w : PatternIndex r → ℚ) (θ : PatternIndex r) : ℝ :=
  average (fun x => (w x : ℝ) * absProjection (cubeRep r θ) (cubeRep r x))

def sparseProjection (r m : ℕ) (y : Fin m → Euclidean (r + 1))
    (θ : PatternIndex r) : ℝ := ∑ j, absProjection (cubeRep r θ) (y j)

/-- Exactly the average-error property in Lemma 10.6, with rational weights
as chosen in its proof. Nonnegative coefficients are absorbed in y. -/
def ProjectionHardness (r : ℕ) (c : ℝ) (w : PatternIndex r → ℚ) : Prop :=
  ∀ m : ℕ, ∀ y : Fin m → Euclidean (r + 1),
    (m : ℝ) ≤ c * Fintype.card (PatternIndex r) / ((r + 1 : ℕ) : ℝ) ^ 2 →
    c / Real.sqrt ((Fintype.card (PatternIndex r) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3) ≤
      average (fun θ => |projectionTarget r w θ - sparseProjection r m y θ|)

def Lemma10_6Statement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ r : ℕ,
    Even (r + 1) → d₀ ≤ r + 1 →
    ∃ w : PatternIndex r → ℚ,
      (∀ x, 1 < (w x : ℝ) ∧ (w x : ℝ) < 2) ∧ ProjectionHardness r c w

/-- Scaling the normalized hard-pattern error to the actual mass/radius of a
group, as in the proof of Lemma 10.4. -/
theorem projection_hardness_rescale {T : Type*} [Fintype T]
    (target approx : T → ℝ) (scale ρ : ℝ) (hscale : 0 ≤ scale)
    (hhard : ρ ≤ average (fun θ => |target θ - approx θ|)) :
    scale * ρ ≤ average (fun θ => |scale * approx θ - scale * target θ|) := by
  have heq : average (fun θ => |scale * approx θ - scale * target θ|) =
      scale * average (fun θ => |target θ - approx θ|) := by
    unfold average
    have hp (θ : T) : |scale * approx θ - scale * target θ| =
        scale * |target θ - approx θ| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hscale, abs_sub_comm]
    simp_rw [hp]
    rw [← Finset.mul_sum]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hhard hscale

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def walshBit (s x : Bool) : ℝ := if s && x then -1 else 1

def walshCharacter {r : ℕ} (s x : PatternIndex r) : ℝ := ∏ i, walshBit (s i) (x i)

theorem walshBit_orthogonality (s t : Bool) :
    (∑ b : Bool, walshBit s b * walshBit t b) = if s = t then 2 else 0 := by
  cases s <;> cases t <;> norm_num [walshBit, Fintype.sum_bool]

theorem walsh_orthogonality {r : ℕ} (s t : PatternIndex r) :
    (∑ x : PatternIndex r, walshCharacter s x * walshCharacter t x) =
      if s = t then (2 : ℝ) ^ r else 0 := by
  calc
    (∑ x : PatternIndex r, walshCharacter s x * walshCharacter t x) =
        ∑ x : PatternIndex r, ∏ i, (walshBit (s i) (x i) * walshBit (t i) (x i)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin r, ∑ b : Bool, walshBit (s i) b * walshBit (t i) b :=
      (Fintype.prod_sum (fun i b => walshBit (s i) b * walshBit (t i) b)).symm
    _ = ∏ i : Fin r, if s i = t i then (2 : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro i hi
      exact walshBit_orthogonality _ _
    _ = if s = t then (2 : ℝ) ^ r else 0 := by
      by_cases hst : s = t
      · subst t
        simp
      · have hcoord : ∃ i, s i ≠ t i := by
          by_contra hn
          apply hst
          funext i
          by_contra hi
          exact hn ⟨i, hi⟩
        obtain ⟨i, hi⟩ := hcoord
        rw [if_neg hst]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def cubeXor {r : ℕ} (x y : PatternIndex r) : PatternIndex r := fun i => Bool.xor (x i) (y i)

theorem cubeXor_involutive {r : ℕ} (x : PatternIndex r) : Function.Involutive (cubeXor x) := by
  intro y
  funext i
  dsimp only [cubeXor]
  cases x i <;> cases y i <;> rfl

def cubeXorEquiv {r : ℕ} (x : PatternIndex r) : PatternIndex r ≃ PatternIndex r :=
  { toFun := cubeXor x
    invFun := cubeXor x
    left_inv := cubeXor_involutive x
    right_inv := cubeXor_involutive x }

theorem walshCharacter_xor {r : ℕ} (s x y : PatternIndex r) :
    walshCharacter s (cubeXor x y) = walshCharacter s x * walshCharacter s y := by
  rw [walshCharacter, walshCharacter, walshCharacter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  dsimp only [cubeXor]
  cases s i <;> cases x i <;> cases y i <;> norm_num [walshBit]

/-- Every translation-invariant cube kernel has the Walsh characters as
eigenvectors. The eigenvalue is its finite Fourier coefficient. -/
theorem walsh_convolution_diagonalization {r : ℕ} (f : PatternIndex r → ℝ)
    (s θ : PatternIndex r) :
    (∑ x : PatternIndex r, f (cubeXor θ x) * walshCharacter s x) =
      walshCharacter s θ * (∑ u : PatternIndex r, f u * walshCharacter s u) := by
  calc
    (∑ x : PatternIndex r, f (cubeXor θ x) * walshCharacter s x) =
        ∑ u : PatternIndex r, f (cubeXor θ (cubeXor θ u)) * walshCharacter s (cubeXor θ u) :=
      ((cubeXorEquiv θ).sum_comp (fun x => f (cubeXor θ x) * walshCharacter s x)).symm
    _ = ∑ u : PatternIndex r, f u * (walshCharacter s θ * walshCharacter s u) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [(cubeXor_involutive θ) u, walshCharacter_xor]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      ring

theorem cubeSign_mul_xor (a b : Bool) :
    cubeSign a * cubeSign b = walshBit true (Bool.xor a b) := by
  cases a <;> cases b <;> norm_num [cubeSign, walshBit]

theorem cubeRep_dot_xor (r : ℕ) (θ x : PatternIndex r) :
    dot (cubeRep r θ) (cubeRep r x) =
      (1 + ∑ i : Fin r, walshBit true (cubeXor θ x i)) / ((r + 1 : ℕ) : ℝ) := by
  have hd : 0 ≤ ((r + 1 : ℕ) : ℝ) := by positivity
  have hs : Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r + 1 : ℕ) : ℝ) =
      ((r + 1 : ℕ) : ℝ) := by nlinarith [Real.sq_sqrt hd]
  unfold dot cubeRep
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  simp_rw [div_mul_div_comm, hs, one_mul, cubeSign_mul_xor]
  rw [← Finset.sum_div]
  dsimp only [cubeXor]
  ring

def projectionCubeKernel (r : ℕ) (g : PatternIndex r) : ℝ :=
  |(1 + ∑ i : Fin r, walshBit true (g i)) / ((r + 1 : ℕ) : ℝ)|

/-- Diagonalization of the actual normalized absolute-projection matrix.
Its quantitative eigenvalue estimates remain separate obligations. -/
theorem projection_matrix_walsh_eigenidentity (r : ℕ) (s θ : PatternIndex r) :
    (∑ x : PatternIndex r,
      (absProjection (cubeRep r θ) (cubeRep r x) / (2 : ℝ) ^ r) * walshCharacter s x) =
      walshCharacter s θ *
        ((∑ u : PatternIndex r, projectionCubeKernel r u * walshCharacter s u) / (2 : ℝ) ^ r) := by
  have hkernel (x : PatternIndex r) :
      absProjection (cubeRep r θ) (cubeRep r x) = projectionCubeKernel r (cubeXor θ x) := by
    rw [absProjection, cubeRep_dot_xor]
    rfl
  simp_rw [hkernel]
  calc
    (∑ x : PatternIndex r, (projectionCubeKernel r (cubeXor θ x) / (2 : ℝ) ^ r) * walshCharacter s x) =
        (∑ x : PatternIndex r, projectionCubeKernel r (cubeXor θ x) * walshCharacter s x) / (2 : ℝ) ^ r := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = _ := by rw [walsh_convolution_diagonalization]; ring

end CapacitatedCoresets
end
end

section

noncomputable section

namespace CapacitatedCoresets

def normalizedCentralBinom (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

theorem normalizedCentralBinom_pos (n : ℕ) : 0 < normalizedCentralBinom n := by
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

theorem normalizedCentralBinom_recurrence (n : ℕ) :
    ((n : ℝ) + 1) * normalizedCentralBinom (n + 1) =
      ((n : ℝ) + 1 / 2) * normalizedCentralBinom n := by
  have h : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * n + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold normalizedCentralBinom
  rw [pow_succ]
  field_simp
  nlinarith

theorem central_binomial_lower_squared (n : ℕ) :
    1 ≤ (4 * (n : ℝ) + 1) * normalizedCentralBinom n ^ 2 := by
  induction n with
  | zero => norm_num [normalizedCentralBinom]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have hpoly : ((n : ℝ) + 1) ^ 2 * (4 * n + 1) ≤
        (4 * n + 5) * ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith
    have h := normalizedCentralBinom_recurrence n
    have hh : ((n : ℝ) + 1) ^ 2 ≤
        ((n : ℝ) + 1) ^ 2 * ((4 * n + 5) * normalizedCentralBinom (n + 1) ^ 2) := by
      calc
        ((n : ℝ) + 1) ^ 2 ≤
            ((n : ℝ) + 1) ^ 2 * ((4 * n + 1) * normalizedCentralBinom n ^ 2) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ih (le_of_lt hp)
        _ ≤ (4 * n + 5) * ((n : ℝ) + 1 / 2) ^ 2 * normalizedCentralBinom n ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right hpoly (sq_nonneg (normalizedCentralBinom n))
          nlinarith only [hm]
        _ = (4 * n + 5) * (((n : ℝ) + 1 / 2) * normalizedCentralBinom n) ^ 2 := by ring
        _ = (4 * n + 5) * (((n : ℝ) + 1) * normalizedCentralBinom (n + 1)) ^ 2 := by rw [h]
        _ = _ := by ring
    have hc := le_of_mul_le_mul_left (show ((n : ℝ) + 1) ^ 2 * 1 ≤
      ((n : ℝ) + 1) ^ 2 * ((4 * n + 5) * normalizedCentralBinom (n + 1) ^ 2) by
        simpa only [mul_one] using hh) hp
    push_cast
    nlinarith only [hc]

theorem central_binomial_upper_squared (n : ℕ) :
    (3 * (n : ℝ) + 1) * normalizedCentralBinom n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [normalizedCentralBinom]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have hpoly : (3 * (n : ℝ) + 4) * ((n : ℝ) + 1 / 2) ^ 2 ≤
        ((n : ℝ) + 1) ^ 2 * (3 * n + 1) := by nlinarith
    have h := normalizedCentralBinom_recurrence n
    have hh : ((n : ℝ) + 1) ^ 2 *
        ((3 * n + 4) * normalizedCentralBinom (n + 1) ^ 2) ≤ ((n : ℝ) + 1) ^ 2 := by
      calc
        ((n : ℝ) + 1) ^ 2 * ((3 * n + 4) * normalizedCentralBinom (n + 1) ^ 2) =
            (3 * n + 4) * (((n : ℝ) + 1) * normalizedCentralBinom (n + 1)) ^ 2 := by ring
        _ = (3 * n + 4) * (((n : ℝ) + 1 / 2) * normalizedCentralBinom n) ^ 2 := by rw [h]
        _ ≤ ((n : ℝ) + 1) ^ 2 * ((3 * n + 1) * normalizedCentralBinom n ^ 2) := by
          have hm := mul_le_mul_of_nonneg_right hpoly (sq_nonneg (normalizedCentralBinom n))
          nlinarith only [hm]
        _ ≤ ((n : ℝ) + 1) ^ 2 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ih (le_of_lt hp)
    have hc := le_of_mul_le_mul_left (show ((n : ℝ) + 1) ^ 2 *
      ((3 * n + 4) * normalizedCentralBinom (n + 1) ^ 2) ≤ ((n : ℝ) + 1) ^ 2 * 1 by
        simpa only [mul_one] using hh) hp
    push_cast
    nlinarith only [hc]

/-- The upper estimate for the binomial coefficient in the denominator of (36).
Enlarge the top index to the next even integer to use the central bound. -/
theorem choose_mul_sqrt_le (n j : ℕ) :
    (n.choose j : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤ 2 * 2 ^ n := by
  let m := (n + 1) / 2
  have h₁ : n ≤ 2 * m := by dsimp [m]; omega
  have h₂ : 2 * m ≤ n + 1 := by dsimp [m]; omega
  have hchoose : (n.choose j : ℝ) ≤ m.centralBinom := by
    exact_mod_cast (Nat.choose_le_choose j h₁).trans (Nat.choose_le_centralBinom j m)
  have htop : (n : ℝ) + 1 ≤ 3 * m + 1 := by
    exact_mod_cast (by omega : n + 1 ≤ 3 * m + 1)
  have hsquare := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hsq : (normalizedCentralBinom m * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
    rw [mul_pow, hsquare]
    exact (mul_le_mul_of_nonneg_left htop (sq_nonneg _)).trans
      (by simpa only [mul_comm] using central_binomial_upper_squared m)
  have hnorm : normalizedCentralBinom m * Real.sqrt ((n : ℝ) + 1) ≤ 1 := by
    nlinarith only [hsq, sq_nonneg (normalizedCentralBinom m * Real.sqrt ((n : ℝ) + 1) - 1)]
  have hpow : (4 : ℝ) ^ m ≤ 2 * 2 ^ n := by
    calc
      (4 : ℝ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) h₂
      _ = _ := by ring
  calc
    (n.choose j : ℝ) * _ ≤ (m.centralBinom : ℝ) * _ :=
      mul_le_mul_of_nonneg_right hchoose (Real.sqrt_nonneg _)
    _ = (normalizedCentralBinom m * Real.sqrt ((n : ℝ) + 1)) * 4 ^ m := by
      unfold normalizedCentralBinom
      field_simp
    _ ≤ 4 ^ m := by simpa using mul_le_mul_of_nonneg_right hnorm (by positivity : 0 ≤ (4 : ℝ) ^ m)
    _ ≤ _ := hpow

/-- Uniform lower bound on the absolute value of the closed expression (36).
Here `n = d/2 - 1` and the Walsh level is `2*j + 2`. -/
theorem projection_coefficient_lower (n j : ℕ) (hj : j ≤ n) :
    1 / (4 * Real.sqrt ((2 : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 2) ^ 3)) ≤
      normalizedCentralBinom j * normalizedCentralBinom (n - j) /
        ((2 * (n : ℝ) + 2) * n.choose j) := by
  let s := Real.sqrt ((n : ℝ) + 1)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs₂ : s ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hroot : Real.sqrt ((2 : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 2) ^ 3) =
      2 * 2 ^ n * (2 * (n : ℝ) + 2) * s := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [pow_succ, mul_comm 2 n, pow_mul, mul_pow, hs₂]
    ring
  have hcent (i : ℕ) (hi : i ≤ n) : 1 ≤ 2 * s * normalizedCentralBinom i := by
    have hr : (4 * (i : ℝ) + 1) ≤ 4 * ((n : ℝ) + 1) := by
      have : (i : ℝ) ≤ n := by exact_mod_cast hi
      linarith
    have h := (central_binomial_lower_squared i).trans
      (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
    have hsq : 1 ≤ (2 * s * normalizedCentralBinom i) ^ 2 := by
      rw [mul_pow, mul_pow, hs₂]
      nlinarith only [h]
    have hpos : 0 < 2 * s * normalizedCentralBinom i :=
      mul_pos (by positivity) (normalizedCentralBinom_pos i)
    exact (one_le_pow_iff_of_nonneg hpos.le (by decide : (2 : ℕ) ≠ 0)).1 hsq
  have hprod := mul_le_mul (hcent j hj) (hcent (n - j) (Nat.sub_le _ _)) (by norm_num)
    (le_of_lt (mul_pos (by positivity) (normalizedCentralBinom_pos _)))
  have hchoose := choose_mul_sqrt_le n j
  change (n.choose j : ℝ) * s ≤ 2 * 2 ^ n at hchoose
  have hden : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  rw [hroot, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcombined := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ (n.choose j : ℝ))
  have hbounded := mul_le_mul_of_nonneg_right hchoose
    (show 0 ≤ 4 * s * normalizedCentralBinom j * normalizedCentralBinom (n - j) from
      le_of_lt (mul_pos (mul_pos (by positivity) (normalizedCentralBinom_pos _))
        (normalizedCentralBinom_pos _)))
  have hfinal : (n.choose j : ℝ) ≤
      8 * 2 ^ n * s * normalizedCentralBinom j * normalizedCentralBinom (n - j) := by
    nlinarith only [hcombined, hbounded]
  have := mul_le_mul_of_nonneg_right hfinal (by positivity : 0 ≤ 2 * (n : ℝ) + 2)
  linarith only [this]

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
open Finset Polynomial
namespace CapacitatedCoresets

/-- Sum of the signs of intersections with a fixed subset, on one level
of the Boolean cube. -/
theorem signed_level_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Finset ι) (hUV : U ⊆ V) (l : ℕ) :
    (∑ S ∈ V.powersetCard l, (-1 : ℝ) ^ (S ∩ U).card) =
      (((1 - X) ^ U.card * (1 + X) ^ (V.card - U.card) : ℝ[X])).coeff l := by
  classical
  let a (i : ι) : ℝ := if i ∈ U then -1 else 1
  have hprod (S : Finset ι) : (∏ i ∈ S, a i) = (-1 : ℝ) ^ (S ∩ U).card := by
    simp [a, Finset.prod_ite, Finset.filter_mem_eq_inter]
  have hterm (i : ι) : 1 + C (a i) * X =
      if i ∈ U then 1 - X else 1 + X := by
    by_cases h : i ∈ U <;> simp [a, h, sub_eq_add_neg]
  have hpoly : (∏ i ∈ V, (1 + C (a i) * X)) =
      (1 - X) ^ U.card * (1 + X) ^ (V.card - U.card) := by
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, ← Finset.sdiff_eq_filter,
      Finset.inter_eq_right.mpr hUV]
    simp [Finset.card_sdiff_of_subset hUV]
  have hexpand : (∏ i ∈ V, (1 + C (a i) * X)) =
      ∑ S ∈ V.powerset, C ((-1 : ℝ) ^ (S ∩ U).card) * X ^ S.card := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_mul_distrib, ← map_prod, hprod]
    simp
  rw [← hpoly, hexpand, Polynomial.finsetSum_coeff]
  simp only [C_mul_X_pow_eq_monomial, coeff_monomial]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp [eq_comm]

/-- Double count the signed pairs of subsets, first fixing the first set,
then fixing the second. This is the coefficient identity before (36). -/
theorem signed_level_reciprocity (n a b : ℕ) :
    (n.choose a : ℝ) * (((1-X)^a * (1+X)^(n-a) : ℝ[X])).coeff b =
      (n.choose b : ℝ) * (((1-X)^b * (1+X)^(n-b) : ℝ[X])).coeff a := by
  classical
  let L (i : ℕ) := (univ : Finset (Fin n)).powersetCard i
  have count (i j : ℕ) :
      (∑ S ∈ L i, ∑ T ∈ L j, (-1 : ℝ) ^ (T ∩ S).card) =
        (n.choose i : ℝ) * (((1-X)^i * (1+X)^(n-i) : ℝ[X])).coeff j := by
    calc
      _ = ∑ _S ∈ L i, (((1-X)^i * (1+X)^(n-i) : ℝ[X])).coeff j := by
        apply Finset.sum_congr rfl
        intro S hS
        have hcard : S.card = i := (Finset.mem_powersetCard.mp hS).2
        simpa [L, hcard] using signed_level_sum univ S (subset_univ _) j
      _ = _ := by simp [L, Finset.card_powersetCard]
  rw [← count a b, Finset.sum_comm, ← count b a]
  simp only [Finset.inter_comm]

private theorem balanced_level_coeff (n j : ℕ) (hj : j ≤ n) :
    (((1 - X) ^ n * (1 + X) ^ n : ℝ[X])).coeff (2*j) =
      (-1 : ℝ)^j * n.choose j := by
  have expand :
      ((1 - X) ^ n * (1 + X) ^ n : ℝ[X]) =
        ∑ k ∈ range (n+1), C ((-1 : ℝ)^k * n.choose k) * X^(2*k) := by
    rw [← mul_pow, show (1-X)*(1+X) = C (-1 : ℝ)*X^2+1 by simp; ring, add_pow]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [mul_pow, ← map_pow, ← pow_mul, one_pow, mul_one, map_mul, C_eq_natCast]
    ring
  rw [expand, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp
  · intro k _ hne
    have h : 2*k ≠ 2*j := by omega
    rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp [h, Ne.symm h]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

/-- The signed double-count at the middle level, including its sign. -/
theorem signed_middle_coefficient (n j : ℕ) (hj : j ≤ n) :
    ((2*n).choose (2*j) : ℝ) *
      (((1-X)^(2*j) * (1+X)^(2*n-2*j) : ℝ[X])).coeff n =
      (n.centralBinom : ℝ) * ((-1 : ℝ)^j * n.choose j) := by
  rw [signed_level_reciprocity, show 2*n-n= n by omega, balanced_level_coeff n j hj]
  rfl

/-- Sum over the four choices of two distinguished signs. The remaining
signed coordinate sum is even in the application to equation (36). -/
theorem abs_two_sign_difference (v : ℤ) :
    |2 * (v : ℝ) + 2| + |2 * (v : ℝ) - 2| - 2 * |2 * (v : ℝ)| =
      if v = 0 then 4 else 0 := by
  rcases lt_trichotomy v 0 with h | rfl | h
  · have hv : (v : ℝ) ≤ -1 := by exact_mod_cast (by omega : v ≤ -1)
    rw [if_neg h.ne, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · norm_num
  · have hv : (1 : ℝ) ≤ v := by exact_mod_cast (by omega : 1 ≤ v)
    rw [if_neg h.ne', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    ring

/-- The full, unnormalized Walsh sum of the absolute sign sum. The subsets
`T` are the negative coordinates and `S` specifies the character. -/
def absoluteSignSum {ι : Type*} [DecidableEq ι] (V S : Finset ι) : ℝ :=
  ∑ T ∈ V.powerset, |(V.card : ℝ) - 2 * T.card| * (-1 : ℝ) ^ (T ∩ S).card

theorem absoluteSignSum_remove_pair {ι : Type*} [DecidableEq ι] (V S : Finset ι)
    (i j : ι) (hi : i ∉ V) (hj : j ∉ V) (hij : i ≠ j) (n : ℕ) (hV : V.card = 2*n) :
    absoluteSignSum (insert i (insert j V)) (insert i (insert j S)) =
      4 * ∑ T ∈ V.powersetCard n, (-1 : ℝ) ^ (T ∩ S).card := by
  classical
  let S' := insert i (insert j S)
  let f (T : Finset ι) := |2 * (n : ℝ) + 2 - 2 * T.card| * (-1 : ℝ) ^ (T ∩ S').card
  have hi' : i ∉ insert j V := by simp [hij, hi]
  have hstart : absoluteSignSum (insert i (insert j V)) S' =
      ∑ T ∈ (insert i (insert j V)).powerset, f T := by
    simp only [absoluteSignSum, f, Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hj,
      hV, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring_nf
  have hlevel : V.powersetCard n = V.powerset.filter (fun T => T.card = n) := by
    ext T
    simp
  change absoluteSignSum _ S' = _
  rw [hstart, Finset.sum_powerset_insert hi', Finset.sum_powerset_insert hj,
    Finset.sum_powerset_insert hj, hlevel, Finset.sum_filter, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hiT : i ∉ T := fun h => hi ((Finset.mem_powerset.mp hT) h)
  have hjT : j ∉ T := fun h => hj ((Finset.mem_powerset.mp hT) h)
  have hiJT : i ∉ insert j T := by simp [hij, hiT]
  have hinter : T ∩ S' = T ∩ S := by
    rw [show S' = insert i (insert j S) by rfl, Finset.inter_insert_of_notMem hiT,
      Finset.inter_insert_of_notMem hjT]
  have hiS : i ∈ S' := by simp [S']
  have hjS : j ∈ S' := by simp [S']
  have hiIT : i ∉ T ∩ S := fun h => hiT (Finset.mem_inter.mp h).1
  have hjIT : j ∉ T ∩ S := fun h => hjT (Finset.mem_inter.mp h).1
  have hiJI : i ∉ insert j (T ∩ S) := by simp [hij, hiIT]
  simp only [f, Finset.insert_inter_of_mem hiS, Finset.insert_inter_of_mem hjS, hinter,
    Finset.card_insert_of_notMem hiT, Finset.card_insert_of_notMem hjT,
    Finset.card_insert_of_notMem hiJT, Finset.card_insert_of_notMem hiIT,
    Finset.card_insert_of_notMem hjIT, Finset.card_insert_of_notMem hiJI,
    Nat.cast_add, Nat.cast_one, pow_succ]
  have hdiff := abs_two_sign_difference ((n : ℤ) - (T.card : ℤ))
  push_cast at hdiff
  by_cases heq : T.card = n
  · subst n
    simp
    ring_nf
    norm_num
    ring
  · have hne : (n : ℤ) - (T.card : ℤ) ≠ 0 := by omega
    rw [if_neg hne] at hdiff
    rw [if_neg heq, mul_zero]
    have hmul := congrArg (fun t : ℝ => t * (-1 : ℝ) ^ (T ∩ S).card) hdiff
    ring_nf at hmul ⊢
    linarith only [hmul]

private theorem central_choose_identity (n j : ℕ) (hj : j ≤ n) :
    (n.centralBinom : ℝ) * (n.choose j : ℝ)^2 =
      ((2*n).choose (2*j) : ℝ) * j.centralBinom * (n-j).centralBinom := by
  have hchoose (a b : ℕ) (h : b ≤ a) :
      (a.choose b : ℝ) = a.factorial / ((b.factorial : ℝ) * (a-b).factorial) := by
    apply (eq_div_iff (by positivity)).2
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  simp only [Nat.centralBinom, hchoose _ _ (show n ≤ 2*n by omega), hchoose n j hj,
    hchoose _ _ (show 2*j ≤ 2*n by omega), hchoose _ _ (show j ≤ 2*j by omega),
    hchoose _ _ (show n-j ≤ 2*(n-j) by omega), show 2*n-n= n by omega,
    show 2*j-j= j by omega, show 2*n-2*j=2*(n-j) by omega,
    show 2*(n-j)-(n-j)= n-j by omega]
  field_simp
  <;> ring

/-- Equation (36) for a nonconstant even character, on the full cube.
Two of its distinguished coordinates are displayed explicitly. -/
theorem absoluteSignSum_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V S : Finset ι) (hS : S ⊆ V) (i j : ι) (hi : i ∉ V) (hj : j ∉ V)
    (hij : i ≠ j) (n l : ℕ) (hV : V.card = 2*n) (hL : S.card = 2*l) (hl : l ≤ n) :
    absoluteSignSum (insert i (insert j V)) (insert i (insert j S)) /
        ((2 * (n : ℝ) + 2) * 2 ^ (2*n+2)) =
      (-1 : ℝ) ^ l * normalizedCentralBinom l * normalizedCentralBinom (n-l) /
        ((2 * (n : ℝ) + 2) * n.choose l) := by
  rw [absoluteSignSum_remove_pair V S i j hi hj hij n hV,
    signed_level_sum V S hS n, hV, hL]
  have hc := signed_middle_coefficient n l hl
  have hbin := central_choose_identity n l hl
  have hlarge : (0 : ℝ) < (2*n).choose (2*l) := by exact_mod_cast Nat.choose_pos (by omega : 2*l ≤ 2*n)
  have hchoose : (0 : ℝ) < n.choose l := by exact_mod_cast Nat.choose_pos hl
  have hp : (2 : ℝ) ^ (2*n+2) = 4 * 4^l * 4^(n-l) := by
    rw [show 2*n+2=2*(n+1) by omega, pow_mul, show (2 : ℝ)^2=4 by norm_num,
      pow_succ, mul_assoc 4, ← pow_add,
      show l + (n-l) = n by omega]
    ring
  rw [hp]
  unfold normalizedCentralBinom
  field_simp
  apply mul_left_cancel₀ hlarge.ne'
  linear_combination (n.choose l : ℝ) * hc + (-1 : ℝ)^l * hbin

/-- Every nonconstant even character has the coefficient given by (36). -/
theorem full_cube_coefficient (n l : ℕ) (S : Finset (Fin (2*n+2))) (hs : S.card = 2*l+2) :
    absoluteSignSum univ S / ((2*(n:ℝ)+2)*2^(2*n+2)) =
      (-1 : ℝ)^l * normalizedCentralBinom l * normalizedCentralBinom (n-l) /
        ((2*(n:ℝ)+2)*n.choose l) := by
  classical
  have hcard : S.card ≤ 2*n+2 := by simpa using card_le_univ S
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let V := ((univ : Finset (Fin (2*n+2))).erase i).erase j
  let T := (S.erase i).erase j
  have hiV : i ∉ V := by simp [V]
  have hjV : j ∉ V := by simp [V]
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
  have hjU : j ∈ (univ : Finset (Fin (2*n+2))).erase i := by simp [Ne.symm hij]
  have hV : V.card = 2*n := by
    simp [V, card_erase_of_mem hjU, card_erase_of_mem (mem_univ i)]
  have hT : T.card = 2*l := by simp [T, card_erase_of_mem hj', card_erase_of_mem hi, hs]
  have hTU : T ⊆ V := Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (subset_univ S))
  have h := absoluteSignSum_coefficient V T hTU i j hiV hjV hij n l hV hT (by omega)
  simpa only [V, T, insert_erase hjU, insert_erase (mem_univ i), insert_erase hj', insert_erase hi] using h

private theorem absoluteSignSum_le_constant {ι : Type*} [DecidableEq ι] (V S : Finset ι) :
    |absoluteSignSum V S| ≤ absoluteSignSum V ∅ := by
  unfold absoluteSignSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun T _ => by simp [abs_mul]

theorem full_cube_eigenvalue_lower (n : ℕ) (S : Finset (Fin (2*n+2))) (he : Even S.card) :
    1 / (4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)) ≤
      |absoluteSignSum univ S / ((2*(n:ℝ)+2)*2^(2*n+2))| := by
  classical
  have hnonempty (T : Finset (Fin (2*n+2))) (l : ℕ) (hT : T.card = 2*l+2) :
      1 / (4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)) ≤
        |absoluteSignSum univ T / ((2*(n:ℝ)+2)*2^(2*n+2))| := by
    have hsize : T.card ≤ 2*n+2 := by simpa using card_le_univ T
    have h₁ := normalizedCentralBinom_pos l
    have h₂ := normalizedCentralBinom_pos (n-l)
    rw [full_cube_coefficient n l T hT, abs_div, abs_mul, abs_mul, abs_pow]
    simpa [abs_of_nonneg h₁.le, abs_of_nonneg h₂.le, abs_of_nonneg (by positivity :
      0 ≤ (2*(n:ℝ)+2) * n.choose l)] using projection_coefficient_lower n l (by omega)
  obtain ⟨m, hm⟩ := he
  cases m with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    let a : Fin (2*n+2) := ⟨0,by omega⟩
    let b : Fin (2*n+2) := ⟨1,by omega⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; change 0=1 at this; omega
    have h := hnonempty {a,b} 0 (by simp [hab])
    apply h.trans
    rw [hS, abs_div, abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact (absoluteSignSum_le_constant _ _).trans (le_abs_self _)
  | succ m => exact hnonempty S m (by omega)

/-- The set of negative coordinates of a Boolean sign vector. -/
def negativeCoords {d : ℕ} (s : PatternIndex d) : Finset (Fin d) :=
  univ.filter fun i => s i = true

private def negativeCoordsEquiv (d : ℕ) : PatternIndex d ≃ Finset (Fin d) where
  toFun := negativeCoords
  invFun S i := decide (i ∈ S)
  left_inv s := by funext i; simp [negativeCoords]
  right_inv S := by ext i; simp [negativeCoords]

private theorem signSum_eq_card {d : ℕ} (u : PatternIndex d) :
    (∑ i, walshBit true (u i)) = (d : ℝ) - 2 * (negativeCoords u).card := by
  have h (i : Fin d) : walshBit true (u i) =
      if i ∈ negativeCoords u then (-1:ℝ) else 1 := by
    cases hu : u i <;> simp [negativeCoords, hu, walshBit]
  simp_rw [h]
  rw [Finset.sum_ite]
  have hc : (negativeCoords u).card ≤ d := by simpa using card_le_univ (negativeCoords u)
  simp only [filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul,
    mul_one, mul_neg, card_sdiff_of_subset (subset_univ _), Nat.cast_sub hc, card_univ, Fintype.card_fin]
  ring

private theorem walshCharacter_eq_inter {d : ℕ} (s u : PatternIndex d) :
    walshCharacter s u = (-1 : ℝ)^((negativeCoords u ∩ negativeCoords s).card) := by
  have h (i : Fin d) : walshBit (s i) (u i) =
      if i ∈ negativeCoords u ∩ negativeCoords s then (-1:ℝ) else 1 := by
    cases hu : u i <;> cases hs : s i <;> simp [negativeCoords, hu, hs, walshBit]
  simp only [walshCharacter, h, Fintype.prod_ite_mem, Finset.prod_const]

theorem fullSignSum_walsh {d : ℕ} (s : PatternIndex d) :
    (∑ u : PatternIndex d, |∑ i, walshBit true (u i)| * walshCharacter s u) =
    absoluteSignSum univ (negativeCoords s) := by
  simp_rw [signSum_eq_card, walshCharacter_eq_inter]
  unfold absoluteSignSum
  rw [Finset.powerset_univ]
  simp only [card_univ, Fintype.card_fin]
  exact (negativeCoordsEquiv d).sum_comp (fun T : Finset (Fin d) =>
    |(d : ℝ) - 2 * T.card| * (-1 : ℝ)^(T ∩ negativeCoords s).card)

private def parityBit {r : ℕ} (s : PatternIndex r) : Bool :=
  if Even (negativeCoords s).card then false else true

private theorem extended_level_even {r : ℕ} (s : PatternIndex r) :
    Even (negativeCoords (Fin.cons (parityBit s) s)).card := by
  have hcard {k : ℕ} (u : PatternIndex k) :
      (negativeCoords u).card = ∑ i, (if u i = true then 1 else 0 : ℕ) := by
    simp [negativeCoords]
  rw [hcard, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← hcard]
  by_cases h : Even (negativeCoords s).card
  · simpa [parityBit, h]
  · simpa [parityBit, h, Nat.even_iff] using (show ((1 + (negativeCoords s).card) % 2 = 0) by
      rw [Nat.even_iff] at h; omega)

private theorem signSum_cons {r : ℕ} (a : Bool) (u : PatternIndex r) :
    (∑ i, walshBit true ((Fin.cons a u : PatternIndex (r+1)) i)) = walshBit true a + ∑ i, walshBit true (u i) := by
  rw [Fin.sum_univ_succ]
  simp

private theorem character_cons {r : ℕ} (a b : Bool) (s u : PatternIndex r) :
    walshCharacter (Fin.cons a s) (Fin.cons b u) = walshBit a b * walshCharacter s u := by
  simp [walshCharacter, Fin.prod_univ_succ]

/-- Splitting off the first sign takes the antipodal quotient. An even
character has the same value on both representatives, accounting for two. -/
theorem projection_full_cube_sum (r : ℕ) (s : PatternIndex r) :
    absoluteSignSum univ (negativeCoords (Fin.cons (parityBit s) s)) =
      2 * ∑ u : PatternIndex r, |1 + ∑ i, walshBit true (u i)| * walshCharacter s u := by
  let f (a : Bool) (u : PatternIndex r) :=
    |walshBit true a + ∑ i, walshBit true (u i)| * (walshBit (parityBit s) a * walshCharacter s u)
  let ones : PatternIndex r := fun _ => true
  have hsum (u : PatternIndex r) : (∑ i, walshBit true ((cubeXor ones u) i)) =
      -(∑ i, walshBit true (u i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    cases h : u i <;> simp [cubeXor, ones, walshBit, h]
  have hsign : walshBit (parityBit s) true = walshCharacter s ones := by
    rw [walshCharacter_eq_inter]
    have hall : negativeCoords ones = univ := by ext i; simp [negativeCoords, ones]
    rw [hall, univ_inter, neg_one_pow_eq_ite]
    by_cases h : Even (negativeCoords s).card <;> simp [parityBit, h, walshBit]
  have hsquare : walshCharacter s ones ^ 2 = 1 := by
    rw [← hsign]; cases parityBit s <;> norm_num [walshBit]
  have hflip (u : PatternIndex r) : f true (cubeXor ones u) = f false u := by
    dsimp only [f]
    rw [hsum, walshCharacter_xor, hsign, show walshBit true true = -1 by rfl,
      show walshBit true false = 1 by rfl,
      show walshBit (parityBit s) false = 1 by cases parityBit s <;> rfl, one_mul]
    rw [show (-1 : ℝ) + -(∑ i, walshBit true (u i)) = -(1 + ∑ i, walshBit true (u i)) by ring, abs_neg]
    linear_combination |1 + ∑ i, walshBit true (u i)| * walshCharacter s u * hsquare
  have heq : (∑ u, f true u) = ∑ u, f false u := by
    calc
      _ = ∑ u, f true (cubeXor ones u) := ((cubeXorEquiv ones).sum_comp (f true)).symm
      _ = _ := Finset.sum_congr rfl fun u _ => hflip u
  let e := Fin.consEquiv (fun _ : Fin (r+1) => Bool)
  let g (u : PatternIndex (r+1)) := |∑ i, walshBit true (u i)| *
    walshCharacter (Fin.cons (parityBit s) s) u
  have hcons (p : Bool × PatternIndex r) : g (e p) = f p.1 p.2 := by
    change |∑ i, walshBit true ((Fin.cons p.1 p.2 : PatternIndex (r+1)) i)| *
      walshCharacter (Fin.cons (parityBit s) s) (Fin.cons p.1 p.2) = _
    rw [signSum_cons, character_cons]
  calc
    _ = ∑ u, g u := (fullSignSum_walsh (Fin.cons (parityBit s) s)).symm
    _ = ∑ p, g (e p) := (e.sum_comp g).symm
    _ = ∑ p : Bool × PatternIndex r, f p.1 p.2 := Finset.sum_congr rfl fun p _ => hcons p
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, heq, two_mul]
      simp only [f, show walshBit true false = 1 by rfl,
        show walshBit (parityBit s) false = 1 by cases parityBit s <;> rfl, one_mul]

/-- Every eigenvalue of the normalized absolute projection matrix on G
has magnitude at least `1/(4 sqrt(N d³))`. -/
theorem projection_walsh_eigenvalue_lower (n : ℕ) (s : PatternIndex (2*n+1)) :
    1 / (4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)) ≤
      |(∑ u : PatternIndex (2*n+1), projectionCubeKernel (2*n+1) u * walshCharacter s u) /
        (2:ℝ)^(2*n+1)| := by
  have h := full_cube_eigenvalue_lower n _ (extended_level_even s)
  rw [projection_full_cube_sum] at h
  have hd : (((2*n+1+1 : ℕ) : ℝ)) = 2*(n:ℝ)+2 := by push_cast; ring
  have hk (u : PatternIndex (2*n+1)) : projectionCubeKernel _ u =
      |1 + ∑ i, walshBit true (u i)| / (2*(n:ℝ)+2) := by
    rw [projectionCubeKernel, abs_div, hd, abs_of_pos (by positivity : 0 < 2*(n:ℝ)+2)]
  simp_rw [hk]
  have rearrange (u : PatternIndex (2*n+1)) :
      |1 + ∑ i, walshBit true (u i)| / (2*(n:ℝ)+2) * walshCharacter s u =
        (|1 + ∑ i, walshBit true (u i)| * walshCharacter s u) / (2*(n:ℝ)+2) := by ring
  simp_rw [rearrange]
  rw [← Finset.sum_div]
  have heq (a : ℝ) : a/(2*(n:ℝ)+2)/2^(2*n+1) =
      2*a/((2*(n:ℝ)+2)*2^(2*n+2)) := by
    rw [show 2*n+2 = (2*n+1)+1 by omega, pow_succ]
    field_simp
    <;> ring
  rwa [heq]

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset

/-- The tangent bound for a positive-radius power cost, after the normalization
of Section 10.4. It also covers z = 1 and zero query distance. -/
theorem localization_power_tangent (z ρ R : ℝ) (hz : 1 ≤ z) (hρ : 0 < ρ) (hR : 0 ≤ R) :
    z * (ρ*R-ρ^2) ≤ ρ^(2-z) * (R^z-ρ^z) := by
  have hh := one_add_mul_self_le_rpow_one_add
    (s := R/ρ-1) (by linarith [div_nonneg hR hρ.le]) hz
  rw [show 1+(R/ρ-1) = R/ρ by ring, Real.div_rpow hR hρ.le] at hh
  have hp := mul_le_mul_of_nonneg_left hh (sq_nonneg ρ)
  have hpow : ρ^(2-z) = ρ^2 / ρ^z := by rw [Real.rpow_sub hρ, Real.rpow_two]
  rw [hpow]
  have hpos := Real.rpow_pos_of_pos hρ z
  field_simp [hpos.ne', hρ.ne'] at hp ⊢
  nlinarith only [hp]

private theorem branch_tangent (ρ R u s : ℝ) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hd : R^2 = ρ^2 + 2*s + u^2) (hcs : s^2 ≤ ρ^2*u^2) :
    0 ≤ ρ*R-ρ^2-s := by
  have hh : (ρ^2+s)^2 ≤ (ρ*R)^2 := by
    rw [mul_pow,hd]
    nlinarith only [hcs]
  have h := (sq_le_sq.mp hh).trans_eq (abs_of_nonneg (mul_nonneg hρ.le hR))
  linarith only [(le_abs_self (ρ^2+s)).trans h]

/-- The baseline's height-one coordinate supplies a dimension-free positive
remainder, quadratic in the unit ball and linear beyond it, as in (28). -/
theorem localization_height_one (ρ R u s : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 3)
    (hR : 0 ≤ R) (hu : 0 ≤ u) (hd : R^2 = ρ^2 + 2*s + u^2)
    (hcs : s^2 ≤ (ρ^2-1)*u^2) :
    min (u^2) u / 24 ≤ ρ*R-ρ^2-s := by
  have hcs' : s^2 ≤ ρ^2*u^2 := by nlinarith only [hcs,sq_nonneg u]
  have hs : s ≤ ρ*u := by
    rw [← mul_pow] at hcs'
    have := (sq_le_sq.mp hcs').trans_eq (abs_of_nonneg (mul_nonneg hρ.le hu))
    exact (le_abs_self s).trans this
  have hR' : R ≤ ρ+u := by
    have h : R^2 ≤ (ρ+u)^2 := by nlinarith only [hs,hd]
    simpa only [abs_of_nonneg hR,abs_of_nonneg (add_nonneg hρ.le hu)] using sq_le_sq.mp h
  let B := ρ*R-ρ^2-s
  have hB : 0 ≤ B := branch_tangent _ _ _ _ hρ hR hd hcs'
  have hprod : u^2 ≤ B * (ρ*R+ρ^2+s) := by
    dsimp [B]
    calc
      u^2 ≤ ρ^2*u^2-s^2 := by nlinarith only [hcs]
      _ = _ := by linear_combination -(ρ^2)*hd
  have hden : ρ*R+ρ^2+s ≤ 6*(3+u) := by
    have h₁ := mul_le_mul_of_nonneg_left hR' hρ.le
    have h₂ := mul_le_mul_of_nonneg_right hρ' (add_nonneg hρ.le hu)
    have h₃ := mul_le_mul_of_nonneg_left hρ' (by norm_num : (0:ℝ)≤3)
    dsimp only [B] at hB
    nlinarith only [hB,h₁,h₂,h₃]
  have h := hprod.trans (mul_le_mul_of_nonneg_left hden hB)
  change min _ _ / 24 ≤ B
  by_cases hsmall : u ≤ 1
  · apply (div_le_iff₀ (by norm_num)).2
    apply (min_le_left _ _).trans
    nlinarith only [h,mul_nonneg hB (sub_nonneg.mpr hsmall)]
  · have hlarge : 1 ≤ u := le_of_not_ge hsmall
    have hpos : 0 < u := by linarith
    apply (div_le_iff₀ (by norm_num)).2
    apply (min_le_right _ _).trans
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [h,mul_nonneg hB (sub_nonneg.mpr hlarge)]

/-- Growth of any fixed branch. The barycenter identity is expressed by the
vanishing of its first variation in the displacement direction. -/
theorem localization_fixed_branch {L : Type*} [Fintype L] (o : L)
    (weight ρ R s : L → ℝ) (z u : ℝ) (hz : 1 ≤ z) (hu : 0 ≤ u)
    (hw : ∀ l, 0 ≤ weight l) (hw₀ : 1/2 ≤ weight o) (hρ : ∀ l, 0 < ρ l)
    (hρ₀ : ρ o ≤ 3) (hR : ∀ l, 0 ≤ R l)
    (hd : ∀ l, (R l)^2 = (ρ l)^2 + 2*s l + u^2)
    (hcs : ∀ l, (s l)^2 ≤ (ρ l)^2 * u^2)
    (hheight : (s o)^2 ≤ ((ρ o)^2-1)*u^2)
    (hbary : ∑ l, weight l * s l = 0) :
    z/48 * min (u^2) u ≤ ∑ l, weight l * (ρ l)^(2-z) * ((R l)^z-(ρ l)^z) := by
  classical
  let B l := ρ l * R l - (ρ l)^2 - s l
  have hB l : 0 ≤ B l := branch_tangent _ _ _ _ (hρ l) (hR l) (hd l) (hcs l)
  have hBo : min (u^2) u / 24 ≤ B o :=
    localization_height_one _ _ _ _ (hρ o) hρ₀ (hR o) hu (hd o) hheight
  have hz' : 0 ≤ z := by linarith
  have hsum : weight o * B o ≤ ∑ l, weight l * B l :=
    single_le_sum (fun l _ => mul_nonneg (hw l) (hB l)) (mem_univ o)
  have ht l := mul_le_mul_of_nonneg_left (localization_power_tangent z (ρ l) (R l) hz
    (hρ l) (hR l)) (hw l)
  calc
    _ ≤ z * (weight o * B o) := by
      have hg := mul_le_mul hw₀ hBo (by positivity : 0 ≤ min (u^2) u/24) (hw o)
      nlinarith only [mul_le_mul_of_nonneg_left hg hz']
    _ ≤ z * ∑ l, weight l * B l := mul_le_mul_of_nonneg_left hsum hz'
    _ = ∑ l, weight l * (z * (ρ l * R l - (ρ l)^2)) := by
      have he : ∑ l, weight l * B l = ∑ l, weight l * (ρ l * R l - (ρ l)^2) := by
        calc
          _ = ∑ l, (weight l * (ρ l*R l-(ρ l)^2) - weight l*s l) := by
            apply sum_congr rfl
            intro l _
            dsimp [B]
            ring
          _ = _ := by rw [sum_sub_distrib, hbary, sub_zero]
      rw [he, mul_sum]
      apply sum_congr rfl
      intro l _
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro l _
      simpa only [mul_assoc] using ht l

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {V L : Type*} [Fintype V] [Fintype L]

/-- Center with projected coordinates c and orthogonal height h, evaluated
on the data hyperplane. -/
def liftedRadius (p c : V → ℝ) (h : ℝ) : ℝ := Real.sqrt (squaredDistance p c + h^2)

theorem liftedRadius_sq (p c : V → ℝ) (h : ℝ) :
    liftedRadius p c h ^ 2 = squaredDistance p c + h^2 :=
  Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg h))

private theorem branch_distance_square (p y c : V → ℝ) (h : ℝ) :
    liftedRadius y c h ^ 2 = liftedRadius p c h ^ 2 +
      2 * dot (y-p) (p-c) + squaredDistance y p := by
  rw [liftedRadius_sq, liftedRadius_sq]
  unfold dot squaredDistance
  rw [Finset.mul_sum, add_right_comm _ (h^2), add_right_comm _ (h^2)]
  congr 1
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

private theorem projection_cauchy (p y c : V → ℝ) :
    dot (y-p) (p-c)^2 ≤ squaredDistance p c * squaredDistance y p := by
  simpa only [dot,squaredDistance,Pi.sub_apply,mul_comm] using
    sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun i => y i-p i) (fun i => p i-c i)

private theorem branch_barycenter_cancellation (weight : L → ℝ) (p y : V → ℝ)
    (c : L → V → ℝ) (hweight : ∑ l, weight l = 1)
    (hp : ∀ i, ∑ l, weight l * c l i = p i) :
    ∑ l, weight l * dot (y-p) (p-c l) = 0 := by
  unfold dot
  simp only [Pi.sub_apply, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  calc
    _ = (y i-p i) * (p i * (∑ l, weight l) - ∑ l, weight l*c l i) := by
      rw [mul_sum,mul_sub,mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro l _
      ring
    _ = 0 := by rw [hweight,hp]; ring

def localizationBranch (weight height : L → ℝ) (c : L → V → ℝ)
    (z : ℝ) (p y : V → ℝ) : ℝ :=
  ∑ l, weight l * (liftedRadius p (c l) (height l))^(2-z) *
    ((liftedRadius y (c l) (height l))^z - (liftedRadius p (c l) (height l))^z)

/-- A height-one baseline and the projected barycenter give (28) for each
branch. All radii in the potential are the actual distances of its centers
from their common minimizing point. -/
theorem localizationBranch_growth (o : L) (weight height : L → ℝ) (c : L → V → ℝ)
    (z : ℝ) (p y : V → ℝ) (hz : 1 ≤ z) (hweight : ∑ l, weight l = 1)
    (hw : ∀ l, 0 ≤ weight l) (hw₀ : 1/2 ≤ weight o)
    (hp : ∀ i, ∑ l, weight l * c l i = p i)
    (hheight : height o = 1) (hρ : ∀ l, 0 < liftedRadius p (c l) (height l))
    (hbase : liftedRadius p (c o) (height o) ≤ 3) :
    z/48 * min (squaredDistance y p) (Real.sqrt (squaredDistance y p)) ≤
      localizationBranch weight height c z p y := by
  let u := Real.sqrt (squaredDistance y p)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu₂ : u^2 = squaredDistance y p := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  nth_rw 1 [← hu₂]
  change z/48 * min (u^2) u ≤ _
  apply localization_fixed_branch o weight
    (fun l => liftedRadius p (c l) (height l)) (fun l => liftedRadius y (c l) (height l))
    (fun l => dot (y-p) (p-c l)) z u hz hu hw hw₀ hρ hbase (fun _ => Real.sqrt_nonneg _)
  · intro l
    rw [hu₂]
    exact branch_distance_square p y (c l) _
  · intro l
    rw [liftedRadius_sq, hu₂]
    exact (projection_cauchy p y (c l)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _))
  · rw [liftedRadius_sq, hheight, one_pow, add_sub_cancel_right, hu₂]
    exact projection_cauchy p y (c o)
  · exact branch_barycenter_cancellation weight p y c hweight hp

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {L : Type*} [Fintype L]

theorem weighted_sum_sum (P : WeightedPointSet X) (f : L → X → ℝ) :
    P.sum (fun x => ∑ l, f l x) = ∑ l, P.sum (f l) := by
  unfold WeightedPointSet.sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem restrict_sum_le (P : WeightedPointSet X) (s : Set X) (f : X → ℝ)
    (hf : ∀ x ∈ P.support, 0 ≤ f x) : (P.restrict s).sum f ≤ P.sum f := by
  rw [WeightedPointSet.restrict_sum]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hs : x ∈ s
  · simp [hs]
  · simp only [hs, if_false]
    exact mul_nonneg (P.nonneg x) (hf x hx)

/-- The mass consequence of coercivity, used to pass from (28) to (29). -/
theorem mass_localization_from_potential (Q : WeightedPointSet X) (far : Set X)
    (Ψ : X → ℝ) (c budget : ℝ) (hc : 0 < c)
    (hΨ : ∀ y ∈ Q.support, 0 ≤ Ψ y)
    (hfar : ∀ y ∈ Q.support, y ∈ far → c ≤ Ψ y)
    (hbudget : Q.sum Ψ ≤ budget) :
    (Q.restrict far).mass ≤ budget / c := by
  have hnear : (Q.restrict far).sum (fun _ => c) ≤ (Q.restrict far).sum Ψ := by
    apply WeightedPointSet.sum_mono
    intro y hy
    have hy' : y ∈ Q.support ∧ y ∈ far := by
      simpa only [WeightedPointSet.restrict_support, Finset.mem_filter] using hy
    exact hfar y hy'.1 hy'.2
  rw [WeightedPointSet.sum_const] at hnear
  apply (le_div_iff₀ hc).2
  exact hnear.trans ((restrict_sum_le Q far Ψ hΨ).trans hbudget)

def queryPotential (coeff : L → ℝ) (g : L → X → ℝ) (a : L → ℝ) (x : X) : ℝ :=
  ∑ l, coeff l * (g l x - a l)

theorem queryPotential_sum (P : WeightedPointSet X)
    (coeff : L → ℝ) (g : L → X → ℝ) (a : L → ℝ) :
    P.sum (queryPotential coeff g a) = ∑ l, coeff l * (P.sum (g l) - P.mass * a l) := by
  change P.sum (fun x => ∑ l, coeff l * (g l x - a l)) = _
  rw [weighted_sum_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [WeightedPointSet.sum_const_mul, WeightedPointSet.sum_sub, WeightedPointSet.sum_const]

/-- Constants in the potential cancel because capacitated coresets have exact mass. -/
theorem queryPotential_comparison (P Q : WeightedPointSet X)
    (hmass : Q.mass = P.mass) (coeff : L → ℝ) (g : L → X → ℝ) (a e : L → ℝ)
    (hcoeff : ∀ l, 0 ≤ coeff l)
    (hcompare : ∀ l, |Q.sum (g l) - P.sum (g l)| ≤ e l) :
    |Q.sum (queryPotential coeff g a) - P.sum (queryPotential coeff g a)| ≤
      ∑ l, coeff l * e l := by
  have heq : Q.sum (queryPotential coeff g a) - P.sum (queryPotential coeff g a) =
      ∑ l, coeff l * (Q.sum (g l) - P.sum (g l)) := by
    rw [queryPotential_sum, queryPotential_sum, ← Finset.sum_sub_distrib, hmass]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [heq]
  calc
    |∑ l, coeff l * (Q.sum (g l) - P.sum (g l))| ≤
        ∑ l, |coeff l * (Q.sum (g l) - P.sum (g l))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, coeff l * e l := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul, abs_of_nonneg (hcoeff l)]
      exact mul_le_mul_of_nonneg_left (hcompare l) (hcoeff l)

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

theorem finiteMin_mono {I : Type*} [Fintype I] [Nonempty I]
    {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : finiteMin f ≤ finiteMin g := by
  obtain ⟨i, hi⟩ := finiteMin_attained g
  rw [← hi]
  exact (finiteMin_le f i).trans (h i)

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

def IsCapacitatedCoreset {d : ℕ} (P Q : WeightedPointSet (Euclidean d))
    (k : ℕ) (z ε : ℝ) : Prop :=
  Q.mass = P.mass ∧ ∀ m, 0 < m → m ≤ k → ∀ C : Fin m → Euclidean d,
    ∀ h : Fin m → ℝ, FeasibleLoad P.mass h →
      |capacitatedCost Q z C h - capacitatedCost P z C h| ≤
        ε * capacitatedCost P z C h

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

def priceSum (h β : Fin k → ℝ) : ℝ := ∑ i, h i * β i

def pricedCost (P : WeightedPointSet X) (c : X → Fin k → ℝ)
    (β : Fin k → ℝ) (γ : ℝ) : ℝ :=
  ordinaryCost P (fun x i => γ * c x i + β i)

theorem Assignment.cost_affine {P : WeightedPointSet X} {h : Fin k → ℝ}
    (a : Assignment P h) (c : X → Fin k → ℝ) (β : Fin k → ℝ) (γ : ℝ) :
    a.cost (fun x i => γ * c x i + β i) = γ * a.cost c + priceSum h β := by
  have hprice : (∑ x : P.support, ∑ i, a.entry x i * β i) = priceSum h β := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, a.col_sum]
    rfl
  have hrow (x : P.support) :
      (∑ i, a.entry x i * (γ * c x i + β i)) =
        γ * (∑ i, a.entry x i * c x i) + ∑ i, a.entry x i * β i := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold Assignment.cost
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hprice]

theorem priced_le_transport_add [Nonempty (Fin k)] (P : WeightedPointSet X)
    (c : X → Fin k → ℝ) (β : Fin k → ℝ) (γ : ℝ) (hγ : 0 < γ)
    {h : Fin k → ℝ} (hh : FeasibleLoad P.mass h) :
    pricedCost P c β γ ≤ γ * transportCost P c h + priceSum h β := by
  have hb : (pricedCost P c β γ - priceSum h β) / γ ≤ transportCost P c h := by
    apply le_transportCost P hh c
    intro a
    have ha := ordinary_le_assignment P (fun x i => γ * c x i + β i) a
    rw [a.cost_affine] at ha
    apply (div_le_iff₀ hγ).2
    change pricedCost P c β γ ≤ _ at ha
    linarith
  have hb' := (div_le_iff₀ hγ).1 hb
  linarith

theorem exists_priced_assignment [Nonempty (Fin k)] (P : WeightedPointSet X)
    (c : X → Fin k → ℝ) (β : Fin k → ℝ) (γ : ℝ) :
    ∃ h : Fin k → ℝ, ∃ a : Assignment P h,
      FeasibleLoad P.mass h ∧ pricedCost P c β γ = γ * a.cost c + priceSum h β := by
  obtain ⟨h, a, hh, ha⟩ := exists_minimizing_assignment P (fun x i => γ * c x i + β i)
  refine ⟨h, a, hh, ?_⟩
  rw [a.cost_affine] at ha
  exact ha.symm

/-- The sandwich `V_P(1-eps) <= V_Q(1) <= V_P(1+eps)` from the paper. -/
theorem priced_sandwich [Nonempty (Fin k)] (P Q : WeightedPointSet X)
    (c : X → Fin k → ℝ) (hc : ∀ x i, 0 ≤ c x i)
    (β : Fin k → ℝ) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hmass : Q.mass = P.mass)
    (hcore : ∀ h, FeasibleLoad P.mass h →
      |transportCost Q c h - transportCost P c h| ≤ ε * transportCost P c h) :
    pricedCost P c β (1 - ε) ≤ pricedCost Q c β 1 ∧
      pricedCost Q c β 1 ≤ pricedCost P c β (1 + ε) := by
  constructor
  · obtain ⟨h, a, hhQ, ha⟩ := exists_priced_assignment Q c β 1
    have hhP : FeasibleLoad P.mass h := by rw [← hmass]; exact hhQ
    have hp := priced_le_transport_add P c β (1 - ε) (sub_pos.mpr hε₁) hhP
    have hlow := (abs_le.mp (hcore h hhP)).1
    have hupper := transportCost_le_assignment Q hc a
    linarith
  · obtain ⟨h, a, hhP, ha⟩ := exists_priced_assignment P c β (1 + ε)
    have hhQ : FeasibleLoad Q.mass h := by rw [hmass]; exact hhP
    have hp := priced_le_transport_add Q c β 1 (by norm_num) hhQ
    have hupper := (abs_le.mp (hcore h hhP)).2
    have ha' := transportCost_le_assignment P hc a
    have hmul := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 1 + ε by linarith)
    linarith

theorem finiteMin_backward_increment [Nonempty (Fin k)]
    (a b : Fin k → ℝ) (ε : ℝ) (j : Fin k)
    (hj : (1 - ε) * a j + b j = finiteMin (fun i => (1 - ε) * a i + b i)) :
    finiteMin (fun i => a i + b i) -
      finiteMin (fun i => (1 - ε) * a i + b i) ≤ ε * a j := by
  have h := finiteMin_le (fun i => a i + b i) j
  rw [← hj]
  linarith

/-- The slope of the lower envelope of affine functions decreases. -/
theorem finiteMin_forward_increment [Nonempty (Fin k)]
    (a b : Fin k → ℝ) (ε : ℝ) (hε : 0 < ε) (j : Fin k)
    (hj : (1 - ε) * a j + b j = finiteMin (fun i => (1 - ε) * a i + b i)) :
    finiteMin (fun i => (1 + ε) * a i + b i) -
      finiteMin (fun i => a i + b i) ≤ ε * a j := by
  obtain ⟨i, hi⟩ := finiteMin_attained (fun i => a i + b i)
  have hminus := finiteMin_le (fun i => (1 - ε) * a i + b i) i
  have hone := finiteMin_le (fun i => a i + b i) j
  rw [← hj] at hminus
  rw [← hi] at hone
  have hcost : a i ≤ a j := by nlinarith
  have hplus := finiteMin_le (fun i => (1 + ε) * a i + b i) i
  rw [← hi]
  have hscaled := mul_le_mul_of_nonneg_left hcost (le_of_lt hε)
  linarith

/-- The generic finite-cost version of Lemma 10.5. -/
theorem priced_comparison [Nonempty (Fin k)] (P Q : WeightedPointSet X)
    (c : X → Fin k → ℝ) (hc : ∀ x i, 0 ≤ c x i)
    (β : Fin k → ℝ) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hmass : Q.mass = P.mass)
    (hcore : ∀ h, FeasibleLoad P.mass h →
      |transportCost Q c h - transportCost P c h| ≤ ε * transportCost P c h)
    (choose : X → Fin k)
    (hchoose : ∀ x ∈ P.support,
      (1 - ε) * c x (choose x) + β (choose x) =
        finiteMin (fun i => (1 - ε) * c x i + β i)) :
    |pricedCost Q c β 1 - pricedCost P c β 1| ≤
      ε * P.sum (fun x => c x (choose x)) := by
  have hs := priced_sandwich P Q c hc β ε (le_of_lt hε₀) hε₁ hmass hcore
  have hback : pricedCost P c β 1 - pricedCost P c β (1 - ε) ≤
      ε * P.sum (fun x => c x (choose x)) := by
    have h := P.sum_mono (fun x hx =>
      finiteMin_backward_increment (c x) β ε (choose x) (hchoose x hx))
    simpa [pricedCost, ordinaryCost, one_mul,
      WeightedPointSet.sum_sub, WeightedPointSet.sum_const_mul] using h
  have hforward : pricedCost P c β (1 + ε) - pricedCost P c β 1 ≤
      ε * P.sum (fun x => c x (choose x)) := by
    have h := P.sum_mono (fun x hx =>
      finiteMin_forward_increment (c x) β ε hε₀ (choose x) (hchoose x hx))
    simpa [pricedCost, ordinaryCost, one_mul,
      WeightedPointSet.sum_sub, WeightedPointSet.sum_const_mul] using h
  exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Lemma 10.5, for the Euclidean coreset definition in this project. -/
theorem lemma10_5_priced_comparison {d K m : ℕ}
    {P Q : WeightedPointSet (Euclidean d)} {z ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hcore : IsCapacitatedCoreset P Q K z ε)
    (hm : 0 < m) (hmK : m ≤ K) (C : Fin m → Euclidean d) (β : Fin m → ℝ)
    (choose : Euclidean d → Fin m)
    (hchoose : ∀ x ∈ P.support,
      (1 - ε) * euclideanCost z C x (choose x) + β (choose x) =
        finiteMin (fun i => (1 - ε) * euclideanCost z C x i + β i)) :
    |pricedCost Q (euclideanCost z C) β 1 - pricedCost P (euclideanCost z C) β 1| ≤
      ε * P.sum (fun x => euclideanCost z C x (choose x)) := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact priced_comparison P Q _ (euclideanCost_nonneg z C) β ε hε₀ hε₁ hcore.1
    (hcore.2 m hm hmK C) choose hchoose

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq L] {J : L → Type*}
    [∀ l, Fintype (J l)] [∀ l, Nonempty (J l)]

def familyRadius (c : ∀ l, J l → V → ℝ) (height : L → ℝ) (l : L) (y : V → ℝ) :=
  finiteMin (fun j => liftedRadius y (c l j) (height l))

def localizationPotential (c : ∀ l, J l → V → ℝ) (height weight ρ : L → ℝ)
    (z : ℝ) (y : V → ℝ) :=
  ∑ l, weight l * ρ l ^ (2-z) * ((familyRadius c height l y)^z - (ρ l)^z)

/-- Equation (28) after minimizing independently over the center families.
Here p assigns the projected barycenter to each tuple of centers. -/
theorem localizationPotential_growth (o : L) (c : ∀ l, J l → V → ℝ)
    (height weight ρ : L → ℝ) (p : (∀ l, J l) → V → ℝ) (z : ℝ) (hz : 1 ≤ z)
    (hw : ∀ l, 0 ≤ weight l) (hw₀ : 1/2 ≤ weight o) (hweightSum : ∑ l, weight l = 1)
    (hρ : ∀ l, 0 < ρ l) (hρ₀ : ρ o ≤ 3) (hheight : height o = 1)
    (hbar : ∀ a i, ∑ l, weight l * c l (a l) i = p a i)
    (hrad : ∀ a l, liftedRadius (p a) (c l (a l)) (height l) = ρ l)
    (y : V → ℝ) :
    let D := finiteMin (fun a => Real.sqrt (squaredDistance y (p a)))
    z/48 * min (D^2) D ≤ localizationPotential c height weight ρ z y := by
  classical
  let D := finiteMin (fun a => Real.sqrt (squaredDistance y (p a)))
  have hn : 0 ≤ D := le_finiteMin _ _ (fun _ => Real.sqrt_nonneg _)
  choose a ha using fun l => finiteMin_attained (fun j => liftedRadius y (c l j) (height l))
  have hD : D ≤ Real.sqrt (squaredDistance y (p a)) := finiteMin_le _ a
  have hs : D^2 ≤ squaredDistance y (p a) :=
    (pow_le_pow_left₀ hn hD 2).trans_eq (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))
  change z/48 * min (D^2) D ≤ _
  calc
    _ ≤ z/48 * min (squaredDistance y (p a)) (Real.sqrt (squaredDistance y (p a))) :=
      mul_le_mul_of_nonneg_left (min_le_min hs hD) (by positivity)
    _ ≤ localizationBranch weight height (fun l => c l (a l)) z (p a) y :=
      localizationBranch_growth o weight height _ z _ _ hz hweightSum hw hw₀ (hbar a) hheight
        (fun l => (hrad a l).symm ▸ hρ l) ((hrad a o).symm ▸ hρ₀)
    _ = _ := by
      unfold localizationBranch localizationPotential familyRadius
      simp_rw [hrad a, ha]

/-- The scalar cost of a circle perturbation. -/
theorem localization_circle_upper (z ρ R τ : ℝ) (hz : 1 ≤ z)
    (hρ : 1 ≤ ρ) (hτ : τ^2 ≤ 1) (hR : 0 ≤ R) (hR₂ : R^2 ≤ ρ^2 + τ^2) :
    ρ^(2-z) * (R^z-ρ^z) ≤ (2^z-1)*τ^2 := by
  have hp : 0 < ρ := by linarith
  have hp₂ : 0 < ρ^2 := by positivity
  let s := τ^2 / ρ^2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := (div_le_one₀ hp₂).mpr (by nlinarith)
  have hquot : R/ρ ≤ 1+s := by
    rw [div_le_iff₀ hp]
    have he : (1+s)*ρ = (ρ^2+τ^2)/ρ := by dsimp [s]; field_simp <;> ring
    rw [he,le_div_iff₀ hp]
    nlinarith [sq_nonneg (R-ρ),sq_nonneg τ]
  have hconv := (convexOn_rpow hz).2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (sub_nonneg.mpr hs₁) hs
    (show 1-s+s=1 by ring)
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at hconv
  rw [show 1-s+s*2=1+s by ring] at hconv
  have hR' := (Real.rpow_le_rpow (div_nonneg hR hp.le) hquot (by linarith : 0 ≤ z)).trans hconv
  rw [Real.div_rpow hR hp.le] at hR'
  have h := mul_le_mul_of_nonneg_left hR' hp₂.le
  have he : ρ^(2-z) = ρ^2/ρ^z := by rw [Real.rpow_sub hp,Real.rpow_two]
  rw [he]
  dsimp only [s] at h
  field_simp [hp.ne',(Real.rpow_pos_of_pos hp z).ne'] at h ⊢
  nlinarith only [h]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset

/-- Lemma 10.5 at zero prices. Every input tie gives the same unpriced cost. -/
theorem localization_nearest_comparison {d k m : ℕ} {z ε : ℝ}
    {P Q : WeightedPointSet (Euclidean d)} (he : 0 < ε) (h₁ : ε < 1)
    (hc : IsCapacitatedCoreset P Q k z ε) (hm : 0 < m) (hmk : m ≤ k)
    (C : Fin m → Euclidean d) :
    let g := fun x => finiteMin (euclideanCost z C x)
    |Q.sum g - P.sum g| ≤ ε * P.sum g := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  choose a ha using fun x => finiteMin_attained (euclideanCost z C x)
  have hf (x : Euclidean d) :
      (1-ε)*euclideanCost z C x (a x) + (0:Fin m → ℝ) (a x) =
        finiteMin (fun i => (1-ε)*euclideanCost z C x i + (0:Fin m → ℝ) i) := by
    simp only [Pi.zero_apply, add_zero]
    apply le_antisymm
    · apply le_finiteMin
      intro i
      rw [ha x]
      exact mul_le_mul_of_nonneg_left (finiteMin_le _ i) (by linarith)
    · exact finiteMin_le _ (a x)
  have h := lemma10_5_priced_comparison he h₁ hc hm hmk C 0 a (fun x _ => hf x)
  simpa only [pricedCost, ordinaryCost, Pi.zero_apply, one_mul, add_zero, ha] using h

/-- Summing the zero-price estimates for the localization potential gives
its budget on Q in terms of its value on P and the ideal squared radii. -/
theorem localization_weighted_budget {X L : Type*} [Fintype L]
    (P Q : WeightedPointSet X) (weight ρ : L → ℝ) (g : L → X → ℝ)
    (z ε : ℝ) (hmass : Q.mass = P.mass) (hweight : ∀ l, 0 ≤ weight l)
    (hρ : ∀ l, 0 < ρ l)
    (hcompare : ∀ l, |Q.sum (g l)-P.sum (g l)| ≤ ε * P.sum (g l)) :
    let Ψ := queryPotential (fun l => weight l * ρ l ^ (2-z)) g (fun l => ρ l^z)
    Q.sum Ψ ≤ (1+ε)*P.sum Ψ + ε*P.mass*∑ l, weight l*(ρ l)^2 := by
  let a l := weight l * ρ l^(2-z)
  have ha l : 0 ≤ a l := mul_nonneg (hweight l) (Real.rpow_nonneg (hρ l).le _)
  let Ψ := queryPotential a g (fun l => ρ l^z)
  have h := (abs_le.mp (queryPotential_comparison P Q hmass a g (fun l => (ρ l)^z) (fun l => ε*P.sum (g l)) ha hcompare)).2
  change Q.sum Ψ - P.sum Ψ ≤ _ at h
  have hsplit : ∑ l, a l * (ε*P.sum (g l)) =
      ε*(P.sum Ψ + P.mass * ∑ l, weight l*(ρ l)^2) := by
    dsimp only [Ψ]
    rw [queryPotential_sum, mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro l _
    have hr : ρ l^(2-z) * ρ l^z = (ρ l)^2 := by
      rw [← Real.rpow_add (hρ l),sub_add_cancel,Real.rpow_two]
    dsimp only [a]
    linear_combination ε*P.mass*weight l*hr
  rw [hsplit] at h
  change Q.sum Ψ ≤ (1+ε)*P.sum Ψ + _
  linarith

/-- Equations (28)–(29), with explicit constants. The two distance
conditions concern actual input and coreset support points. -/
theorem localization_mass_from_growth {X L : Type*} [Fintype L]
    (P Q : WeightedPointSet X) (far : Set X) (D : X → ℝ)
    (weight ρ : L → ℝ) (g : L → X → ℝ) (z ε η τ : ℝ)
    (hz : 1 ≤ z) (he : 0 < ε) (h₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hτ : τ^2 ≤ ε) (hmass : Q.mass = P.mass) (hweightSum : ∑ l, weight l = 1)
    (hw : ∀ l, 0 ≤ weight l) (hρ : ∀ l, 1 ≤ ρ l)
    (hcompare : ∀ l, |Q.sum (g l)-P.sum (g l)| ≤ ε * P.sum (g l))
    (hcircle : ∀ l x, x ∈ P.support → ∃ R : ℝ, 0 ≤ R ∧
      R^2 ≤ (ρ l)^2 + τ^2 ∧ g l x ≤ R^z)
    (hD : ∀ x, 0 ≤ D x) (hfar : ∀ x ∈ Q.support, x ∈ far → 3*η/4 ≤ D x)
    (hgrowth : ∀ x ∈ Q.support, z/48*min ((D x)^2) (D x) ≤
      queryPotential (fun l => weight l * ρ l ^ (2-z)) g (fun l => ρ l^z) x) :
    (Q.restrict far).mass ≤ ε * P.mass * (2*(2^z-1) + ∑ l, weight l*(ρ l)^2) /
      (z/48 * (3*η/4)^2) := by
  let Ψ := queryPotential (fun l => weight l * ρ l^(2-z)) g (fun l => ρ l^z)
  have hz' : 0 < z := by linarith
  have hpow : 0 ≤ (2:ℝ)^z-1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hz'.le)
  have hpoint (x : X) (hx : x ∈ P.support) : Ψ x ≤ (2^z-1)*τ^2 := by
    calc
      _ ≤ ∑ l, weight l * ((2^z-1)*τ^2) := by
        apply sum_le_sum
        intro l _
        obtain ⟨R,hR,hR₂,hl⟩ := hcircle l x hx
        have h := localization_circle_upper z (ρ l) R τ hz (hρ l) (hτ.trans h₁) hR hR₂
        have hc : 0 ≤ ρ l^(2-z) := Real.rpow_nonneg (by linarith [hρ l]) _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (sub_le_sub_right hl _) hc).trans h) (hw l)
      _ = _ := by rw [← sum_mul, hweightSum,one_mul]
  have hP := P.sum_mono (f := Ψ) (g := fun _ => (2^z-1)*τ^2) hpoint
  rw [WeightedPointSet.sum_const] at hP
  have hQ := localization_weighted_budget P Q weight ρ g z ε hmass hw
    (fun l => by linarith [hρ l]) hcompare
  change Q.sum Ψ ≤ (1+ε)*P.sum Ψ + _ at hQ
  apply mass_localization_from_potential Q far Ψ _ _ (by positivity)
  · intro x hx
    exact (mul_nonneg (by positivity) (le_min (sq_nonneg _) (hD x))).trans (hgrowth x hx)
  · intro x hx hf
    have ht := hfar x hx hf
    have hs : 0 ≤ 3*η/4 := by positivity
    have hsmall : 3*η/4 ≤ 1 := by linarith
    apply le_trans _ (hgrowth x hx)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_min (pow_le_pow_left₀ hs ht 2) (by nlinarith only [ht,mul_nonneg hs (sub_nonneg.mpr hsmall)])
  · have hn := P.mass_nonneg
    have h := hP.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hτ hpow) hn)
    have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+ε by linarith)
    have hconst := mul_nonneg (sub_nonneg.mpr h₁) (mul_nonneg hn (mul_nonneg hpow he.le))
    nlinarith only [hQ,hb,hconst]

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset

/-- Five mutually orthogonal coordinate blocks: cluster, row, copy, pattern
and the unused coordinates (which include the circle and the reserve). -/
abbrev GridAxis (B q D d : ℕ) (E : Type*) := Fin B ⊕ (Fin q ⊕ (Fin D ⊕ (Fin d ⊕ E)))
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

def gridBlocks {B q D d : ℕ} {E : Type*}
    (b : Fin B → ℝ) (i : Fin q → ℝ) (a : Fin D → ℝ) (s : Fin d → ℝ) (v : E → ℝ) :
    GridAxis B q D d E → ℝ := Sum.elim b (Sum.elim i (Sum.elim a (Sum.elim s v)))

def spike {I : Type*} [DecidableEq I] (i : I) (t : ℝ) (j : I) := if j= i then t else 0

theorem grid_dot {B q D d : ℕ} {E : Type*} [Fintype E]
    (b b' : Fin B → ℝ) (i i' : Fin q → ℝ) (a a' : Fin D → ℝ)
    (s s' : Fin d → ℝ) (v v' : E → ℝ) :
    dot (gridBlocks b i a s v) (gridBlocks b' i' a' s' v') =
      dot b b' + (dot i i' + (dot a a' + (dot s s' + dot v v'))) := by
  simp [dot, gridBlocks, Fintype.sum_sum_type]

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
abbrev GridTuple (B q D d : ℕ) := ∀ l, GridChoices B q D d l

/-- The ideal location (22) associated with a tuple of centers. -/
def gridIdeal (t ξ : ℝ) (a : GridTuple B q D d) : GridAxis B q D d E → ℝ :=
  gridBlocks (spike (a (.inl false)) t) (spike (a (.inl true)) 1)
    (gridSigns (fun r => a (.inr (.inl r))) 1)
    (gridSigns (fun r => a (.inr (.inr r))) ξ) 0

def gridWeight (T ξ : ℝ) : GridFamily D d → ℝ
  | .inl false => 1 - (1+Real.sqrt D+ξ*Real.sqrt d)/T
  | .inl true => 1/T
  | .inr (.inl _) => 1/(T*Real.sqrt D)
  | .inr (.inr _) => ξ/(T*Real.sqrt d)

def gridHeight : GridFamily D d → ℝ
  | .inl false => 1
  | _ => 0

def gridCenter (T t ξ : ℝ) (l : GridFamily D d) (j : GridChoices B q D d l) :
    GridAxis B q D d E → ℝ := match l, j with
  | .inl false, b => gridBlocks (spike b (t / gridWeight (D:=D) (d:=d) T ξ (.inl false))) 0 0 0 0
  | .inl true, i => gridBlocks 0 (spike i T) 0 0 0
  | .inr (.inl r), s => gridBlocks 0 0 (spike r (T*cubeSign s)) 0 0
  | .inr (.inr r), s => gridBlocks 0 0 0 (spike r (T*cubeSign s)) 0

def gridLocalizationT (D d : ℕ) (t ξ : ℝ) := 8*t*(1+Real.sqrt D+ξ*Real.sqrt d)

theorem grid_base_weight (t ξ : ℝ) (ht : 2 ≤ t) (hξ : 0 ≤ ξ) :
    gridWeight (D:=D) (d:=d) (gridLocalizationT D d t ξ) ξ (.inl false) = 1-1/(8*t) := by
  have hp : 0 < 1+Real.sqrt D+ξ*Real.sqrt d := by positivity
  unfold gridLocalizationT gridWeight
  field_simp

theorem grid_weight_sum [NeZero D] [NeZero d] (T ξ : ℝ) (hT : 0 < T) :
    ∑ l : GridFamily D d, gridWeight T ξ l = 1 := by
  have hD : 0 < Real.sqrt (D:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D))
  have hd : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  simp only [Fintype.sum_sum_type,Fintype.sum_bool,gridWeight,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hs (m : ℕ) (h : 0 < Real.sqrt (m:ℝ)) (v : ℝ) :
      (m:ℝ)*(v/(T*Real.sqrt m)) = v*Real.sqrt m/T := by
    field_simp
    linear_combination -v*Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)
  rw [hs D hD, hs d hd]
  ring

theorem grid_barycenter [NeZero D] [NeZero d] (T t ξ : ℝ) (hT : 0 < T)
    (hbase : 0 < gridWeight (D:=D) (d:=d) T ξ (.inl false))
    (a : GridTuple B q D d) (v : GridAxis B q D d E) :
    ∑ l : GridFamily D d, gridWeight T ξ l * gridCenter T t ξ l (a l) v =
      gridIdeal t ξ a v := by
  have hD : 0 < Real.sqrt (D:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D))
  have hd : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  rcases v with b|i|r|s|e
  all_goals simp only [Fintype.sum_sum_type,Fintype.sum_bool,gridCenter,gridIdeal,gridBlocks,
    Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,zero_add]
  · unfold spike
    split <;> simp_all [hbase.ne'] <;> field_simp
  · simp [gridWeight,spike,mul_ite,hT.ne']
  · simp [gridWeight,spike,gridSigns,mul_ite,hT.ne',hD.ne',eq_comm]
    <;> field_simp <;> ring
  · simp [gridWeight,spike,gridSigns,mul_ite,hT.ne',hd.ne',eq_comm]
    <;> field_simp <;> ring

theorem gridIdeal_norm_sq [NeZero D] [NeZero d] [Fintype E] (t ξ : ℝ)
    (a : GridTuple B q D d) : normSq (gridIdeal (E:=E) t ξ a) = t^2 + 2 + ξ^2 := by
  simp only [normSq,gridIdeal,grid_dot,spike_norm_sq,gridSigns_norm_sq]
  have hz : dot (0:E → ℝ) 0 = 0 := by simp [dot]
  rw [hz]; ring

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D d : ℕ} {E : Type*} [Fintype E]

theorem grid_dot_zero {I : Type*} [Fintype I] (x : I → ℝ) : dot x 0 = 0 := by simp [dot]

def gridCenterScale (T t ξ : ℝ) : GridFamily D d → ℝ
  | .inl false => t / gridWeight (D:=D) (d:=d) T ξ (.inl false)
  | _ => T
def gridAlignment (T t ξ : ℝ) : GridFamily D d → ℝ
  | .inl false => t * gridCenterScale (D:=D) (d:=d) T t ξ (.inl false)
  | .inl true => T
  | .inr (.inl _) => T/Real.sqrt D
  | .inr (.inr _) => ξ*T/Real.sqrt d

private theorem gridCenter_norm_sq (T t ξ : ℝ) (l : GridFamily D d) (j : GridChoices B q D d l) :
    normSq (gridCenter (E:=E) T t ξ l j) = gridCenterScale T t ξ l ^ 2 := by
  rcases l with b|r|s
  · cases b <;> simp [normSq,gridCenter,grid_dot,grid_dot_zero,spike_norm_sq,gridCenterScale] <;> simp [dot,spike,ite_mul,mul_ite,pow_two]
  · simp [normSq,gridCenter,grid_dot,grid_dot_zero,spike_norm_sq,gridCenterScale,mul_pow,cubeSign_sq]
  · simp [normSq,gridCenter,grid_dot,grid_dot_zero,spike_norm_sq,gridCenterScale,mul_pow,cubeSign_sq]

private theorem gridIdeal_dot_center (T t ξ : ℝ) (l : GridFamily D d) (a : GridTuple B q D d) :
    dot (gridIdeal (E:=E) t ξ a) (gridCenter T t ξ l (a l)) = gridAlignment T t ξ l := by
  rcases l with b|r|s
  · cases b <;> simp [gridIdeal,gridCenter,grid_dot,grid_dot_zero,dot_spike_right,spike,
      gridAlignment,gridCenterScale] <;> simp [dot,spike,ite_mul,mul_ite]
  · cases h : (a (.inr (.inl r)) : Bool) <;>
      simp [gridIdeal,gridCenter,grid_dot,grid_dot_zero,dot_spike_right,gridSigns,gridAlignment,h,cubeSign]
      <;> ring
  · cases h : (a (.inr (.inr s)) : Bool) <;>
      simp [gridIdeal,gridCenter,grid_dot,grid_dot_zero,dot_spike_right,gridSigns,gridAlignment,h,cubeSign]
      <;> ring

def gridRadius (T t ξ : ℝ) (l : GridFamily D d) : ℝ :=
  Real.sqrt (t^2+2+ξ^2 + gridCenterScale T t ξ l^2 - 2*gridAlignment T t ξ l + gridHeight l^2)

theorem gridRadius_realized [NeZero D] [NeZero d] (T t ξ : ℝ) (a : GridTuple B q D d)
    (l : GridFamily D d) :
    liftedRadius (gridIdeal (E:=E) t ξ a) (gridCenter T t ξ l (a l)) (gridHeight l) =
      gridRadius T t ξ l := by
  simp only [liftedRadius, squaredDistance_eq, gridIdeal_norm_sq, gridCenter_norm_sq,
    gridIdeal_dot_center,gridRadius]

theorem grid_sqrt_ge_one (n : ℕ) [NeZero n] : 1 ≤ Real.sqrt (n:ℝ) := by
  rw [Real.one_le_sqrt]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)

theorem gridRadius_bounds [NeZero D] [NeZero d] (t ξ : ℝ) (ht : 2 ≤ t)
    (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) :
    let T := gridLocalizationT D d t ξ
    let ρ := gridRadius (D:=D) (d:=d) T t ξ
    (∀ l, 1 ≤ ρ l) ∧ ρ (.inl false) ≤ 3 ∧
    (∀ l, l ≠ .inl false → (ρ l)^2 ≤ 4*T^2) := by
  let T := gridLocalizationT D d t ξ
  let w := gridWeight (D:=D) (d:=d) T ξ (.inl false)
  have hw : w = 1-1/(8*t) := grid_base_weight _ _ ht hξ
  have ht' : 0 < t := by linarith
  have hw₀ : 1/2 ≤ w := by rw [hw]; have h := (div_le_iff₀ (by positivity : 0 < 8*t)).2
                                              (show 1 ≤ (1/2)*(8*t) by linarith); linarith
  have hw' : 0 < w := by linarith
  have hwt : t-w*t = 1/8 := by rw [hw]; field_simp <;> ring
  have hgap : t/w-t = (1/8)/w := by field_simp; linarith
  have hg₀ : 0 ≤ t/w-t := by rw [hgap]; positivity
  have hg₁ : t/w-t ≤ 2 := by rw [hgap]; exact (div_le_iff₀ hw').2 (by linarith)
  have hbase : gridRadius (D:=D) (d:=d) T t ξ (.inl false) =
      Real.sqrt (3+ξ^2+(t/w-t)^2) := by
    unfold gridRadius gridHeight gridCenterScale gridAlignment
    change Real.sqrt _ = Real.sqrt _
    congr 1
    dsimp [w,gridCenterScale]
    ring
  have hD := grid_sqrt_ge_one D
  have hd := grid_sqrt_ge_one d
  have hT₀ : 8*t ≤ T := by
    dsimp [T,gridLocalizationT]
    apply le_mul_of_one_le_right (by positivity)
    linarith [mul_nonneg hξ (Real.sqrt_nonneg (d:ℝ)), Real.sqrt_nonneg (D:ℝ)]
  have hT : 0 ≤ T := by linarith
  have hs (l : GridFamily D d) (hl : l ≠ .inl false) :
      gridCenterScale (D:=D) (d:=d) T t ξ l = T ∧ gridHeight l = 0 ∧
      0 ≤ gridAlignment T t ξ l ∧ gridAlignment T t ξ l ≤ T := by
    rcases l with b|r|s
    · cases b <;> simp_all [gridCenterScale,gridHeight,gridAlignment]
    · simp only [gridCenterScale,gridHeight,gridAlignment,true_and]
      exact ⟨by positivity, div_le_self hT hD⟩
    · simp only [gridCenterScale,gridHeight,gridAlignment,true_and]
      exact ⟨by positivity,(div_le_self (mul_nonneg hξ hT) hd).trans (mul_le_of_le_one_left hT hξ₁)⟩
  have hnonbase (l : GridFamily D d) (hl : l ≠ .inl false) :
      1 ≤ (gridRadius T t ξ l)^2 ∧ (gridRadius T t ξ l)^2 ≤ 4*T^2 := by
    obtain ⟨hS,hh,ha,hb⟩ := hs l hl
    have hlo : 1 ≤ t^2+2+ξ^2+T^2-2*gridAlignment T t ξ l := by nlinarith [sq_nonneg (T-1),sq_nonneg t,sq_nonneg ξ]
    rw [gridRadius,hS,hh,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sq_sqrt (by linarith)]
    constructor
    · exact hlo
    · have hcmp := pow_le_pow_left₀ (by positivity : 0 ≤ 8*t) hT₀ 2
      nlinarith [mul_nonneg (sub_nonneg.mpr hξ₁) (by linarith : 0 ≤ 1+ξ),
        mul_nonneg (by linarith : 0 ≤ t-2) (by linarith : 0 ≤ t+2)]
  refine ⟨fun l => ?_, ?_, fun l hl => (hnonbase l hl).2⟩
  · by_cases h : l = .inl false
    · rw [h,hbase,Real.one_le_sqrt]
      nlinarith [sq_nonneg ξ,sq_nonneg (t/w-t)]
    · have h := (hnonbase l h).1
      change 1 ≤ gridRadius T t ξ l
      have hn : 0 ≤ gridRadius T t ξ l := Real.sqrt_nonneg _
      exact (sq_le_sq₀ zero_le_one hn).mp (by simpa only [one_pow] using h)
  · rw [hbase, Real.sqrt_le_left (by norm_num)]
    nlinarith [pow_le_pow_left₀ hg₀ hg₁ 2, pow_le_pow_left₀ hξ hξ₁ 2]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
theorem grid_weight_nonneg {D d : ℕ} (t ξ : ℝ) (ht : 2 ≤ t) (hξ : 0 ≤ ξ) :
    ∀ l : GridFamily D d, 0 ≤ gridWeight (gridLocalizationT D d t ξ) ξ l := by
  have ht₀ : 0 ≤ t := by linarith
  intro l
  rcases l with b|r|s
  · cases b
    · rw [grid_base_weight _ _ ht hξ]
      have ht' : 0 < t := by linarith
      have h := (div_le_one₀ (by positivity : 0 < 8*t)).2 (by linarith : 1 ≤ 8*t)
      linarith
    · dsimp [gridWeight,gridLocalizationT]
      positivity
  · dsimp [gridWeight,gridLocalizationT]
    positivity
  · dsimp [gridWeight,gridLocalizationT]
    positivity

/-- The ideal input budget of the center table in the proof of (29). -/
theorem grid_radii_budget (D d : ℕ) [NeZero D] [NeZero d] (t ξ : ℝ)
    (ht : 2 ≤ t) (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hξd : ξ*Real.sqrt d ≤ 1) :
    let T := gridLocalizationT D d t ξ
    ∑ l : GridFamily D d, gridWeight T ξ l * gridRadius T t ξ l ^ 2 ≤ 300*t*D := by
  let A := 1+Real.sqrt D+ξ*Real.sqrt d
  let T := gridLocalizationT D d t ξ
  let w := gridWeight (D:=D) (d:=d) T ξ
  let ρ := gridRadius (D:=D) (d:=d) T t ξ
  let o : GridFamily D d := .inl false
  have ht' : 0 < t := by linarith
  have hD := grid_sqrt_ge_one D
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne D)
  have ha : 0 < A := by dsimp [A]; positivity
  have hT : 0 < T := by change 0 < 8*t*A; positivity
  have hw := grid_weight_nonneg (D:=D) (d:=d) t ξ ht hξ
  have hsum : ∑ l, w l = 1 := grid_weight_sum T ξ hT
  obtain ⟨hpos,ho,hr⟩ := gridRadius_bounds (D:=D) (d:=d) t ξ ht hξ hξ₁
  have ho' : ρ o ^ 2 ≤ 9 := by
    have h := pow_le_pow_left₀ (by linarith [hpos o] : 0 ≤ ρ o) ho 2
    norm_num at h; exact h
  have henergy : ∑ l, w l * ρ l ^ 2 ≤ w o*9+(1-w o)*(4*T^2) := by
    calc
      _ ≤ ∑ l, (w l*(4*T^2) + if l= o then w o*(9-4*T^2) else 0) := by
        apply sum_le_sum
        intro l _
        by_cases hl : l= o
        · subst l; rw [if_pos rfl]; nlinarith only [mul_le_mul_of_nonneg_left ho' (hw o)]
        · rw [if_neg hl,add_zero]
          exact mul_le_mul_of_nonneg_left (hr l hl) (hw l)
      _ = _ := by rw [sum_add_distrib,← sum_mul,hsum]; simp; ring
  have hbase : w o = 1-1/(8*t) := grid_base_weight _ _ ht hξ
  have hbound : A ≤ 3*Real.sqrt D := by dsimp only [A]; linarith
  have hA := pow_le_pow_left₀ ha.le hbound 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg D)] at hA
  have he : (1-w o)*(4*T^2) = 32*t*A^2 := by
    rw [hbase]; change _ *(4*(8*t*A)^2)=_; field_simp <;> ring
  rw [he] at henergy
  have hw₁ : w o ≤ 1 := by rw [hbase]; linarith [show 0 ≤ 1/(8*t) by positivity]
  change ∑ l, w l * ρ l ^ 2 ≤ _
  nlinarith only [henergy,hw₁,mul_le_mul_of_nonneg_left hA ht'.le,
    mul_le_mul_of_nonneg_left hD' ht'.le,ht]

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

/-- Orthogonal circle displacements add a common squared radius. -/
theorem orthogonal_perturbation_distance (p b c : V → ℝ) (h : dot (p - b) c = 0) :
    squaredDistance (p + c) b = squaredDistance p b + normSq c := by
  have heq : p + c - b = (p - b) + c := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [squaredDistance_eq_normSq_sub, heq, normSq_add, h,
    ← squaredDistance_eq_normSq_sub]
  ring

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

end CapacitatedCoresets
end
end

section

noncomputable section

namespace CapacitatedCoresets

def logScale (k : ℕ) (ε : ℝ) : ℝ := 1 + Real.log ((k : ℝ) / ε)

def logLower (c : ℝ) (p k : ℕ) (ε rate : ℝ) : ℝ := c * rate / logScale k ε ^ p

def capacitatedParametricRate (z k : ℕ) (ε t : ℝ) : ℝ :=
  (k : ℝ) * ε ^ (-2 : ℝ) * min (k : ℝ) (t ^ (2 : ℕ)) * t ^ ((z : ℝ) - 2)

theorem logScale_pos (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    0 < logScale k ε := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hratio : (1 : ℝ) ≤ (k : ℝ) / ε := (le_div_iff₀ hε₀).2 (by linarith)
  have hlog := Real.log_nonneg hratio
  unfold logScale
  linarith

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

def Lemma10_4Statement : Prop :=
  ∀ z : ℕ, 1 ≤ z → ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∃ p : ℕ,
    ∀ k : ℕ, 4 ≤ k → ∀ ε t : ℝ, 0 < ε → ε < 1 / 4 → 2 ≤ t →
      ε * t * logScale k ε ^ (z + 20) ≤ κ →
      CapacitatedHardInstance k z ε (logLower c p k ε (capacitatedParametricRate z k ε t))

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

theorem disjoint_support_count (Q : WeightedPointSet X) (s : A → Finset X)
    (hsub : ∀ a, s a ⊆ Q.support)
    (hdis : ∀ a b, a ≠ b → Disjoint (s a) (s b)) :
    ∑ a, (s a).card ≤ Q.supportSize := by
  classical
  have hd : (↑(Finset.univ : Finset A) : Set A).PairwiseDisjoint s := by
    intro a ha b hb hab
    exact hdis a b hab
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hx
  exact hsub a hx

/-- An allocation has at most one cell label for every retained site. -/
structure RepresentativeAllocation (Q : WeightedPointSet X) (A C : Type*) where
  sites : A → C → Finset X
  subset_support : ∀ a c, sites a c ⊆ Q.support
  disjoint : ∀ p q : A × C, p ≠ q →
    Disjoint (sites p.1 p.2) (sites q.1 q.2)

namespace RepresentativeAllocation

def count {Q : WeightedPointSet X} (s : RepresentativeAllocation Q A C)
    (a : A) (c : C) : ℕ := (s.sites a c).card

theorem total_count_le {Q : WeightedPointSet X} (s : RepresentativeAllocation Q A C) :
    (∑ a, ∑ c, (s.count a c : ℝ)) ≤ (Q.supportSize : ℝ) := by
  have hn := disjoint_support_count Q (fun p : A × C => s.sites p.1 p.2)
    (fun p => s.subset_support p.1 p.2) s.disjoint
  have hr : ((∑ p : A × C, (s.sites p.1 p.2).card : ℕ) : ℝ) ≤ Q.supportSize :=
    by exact_mod_cast hn
  simpa [count, Fintype.sum_prod_type] using hr

end RepresentativeAllocation

/-- If light cells each force error rho and the total error is small, at least
half the cells need more than m0 representatives. We retain a non-strict real
bound, sufficient for all the paper's asymptotic conclusions. -/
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

theorem count_copies_from_error (m : A → C → ℕ) (e : A → C → ℝ)
    (good : Finset A) (m₀ : ℕ) (ρ fraction K : ℝ)
    (hρ : 0 < ρ) (he : ∀ a c, 0 ≤ e a c)
    (hhard : ∀ a c, m a c ≤ m₀ → ρ ≤ e a c)
    (hbudget : ∀ a ∈ good, ∑ c, e a c ≤ (Fintype.card C : ℝ) * ρ / 2)
    (hgood : fraction * Fintype.card A ≤ (good.card : ℝ))
    (hsupport : (∑ a, ∑ c, (m a c : ℝ)) ≤ K) :
    fraction * Fintype.card A * Fintype.card C * m₀ / 2 ≤ K := by
  have hcell (a : A) (ha : a ∈ good) :=
    count_cells_from_error (m a) (e a) m₀ ρ hρ (he a) (hhard a) (hbudget a ha)
  have hsum : (good.card : ℝ) * ((Fintype.card C : ℝ) * m₀ / 2) ≤ K := by
    calc
      (good.card : ℝ) * ((Fintype.card C : ℝ) * m₀ / 2) =
          ∑ _a ∈ good, (Fintype.card C : ℝ) * m₀ / 2 := by simp
      _ ≤ ∑ a ∈ good, ∑ c, (m a c : ℝ) := Finset.sum_le_sum hcell
      _ ≤ ∑ a, ∑ c, (m a c : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun a _ _ => Finset.sum_nonneg (fun c _ => Nat.cast_nonneg _))
      _ ≤ K := hsupport
  have hnonneg : (0 : ℝ) ≤ (Fintype.card C : ℝ) * m₀ / 2 := by positivity
  calc
    fraction * Fintype.card A * Fintype.card C * m₀ / 2 =
        (fraction * Fintype.card A) * ((Fintype.card C : ℝ) * m₀ / 2) := by ring
    _ ≤ (good.card : ℝ) * ((Fintype.card C : ℝ) * m₀ / 2) :=
      mul_le_mul_of_nonneg_right hgood hnonneg
    _ ≤ K := hsum

/-- Quantitative common core of the main counting arguments. The measurement
bound holds for all row directions and all selected columns simultaneously. -/
theorem count_from_selected_errors [Nonempty T]
    (m : A → I × J → ℕ) (e : A → I → J → T → ℝ)
    (good : Finset A) (m₀ : ℕ) (ρ δ fraction K : ℝ)
    (hρ : 0 < ρ)
    (hhard : ∀ a i j, m a (i, j) ≤ m₀ →
      ρ ≤ average (fun t => |e a i j t|))
    (hmeasure : ∀ a ∈ good, ∀ θ : I → T, ∀ s : I → Finset J,
      |∑ i, ∑ j ∈ s i, e a i j (θ i)| ≤ δ)
    (hbudget : 2 * δ ≤ (Fintype.card I : ℝ) * Fintype.card J * ρ / 2)
    (hgood : fraction * Fintype.card A ≤ (good.card : ℝ))
    (hsupport : (∑ a, ∑ p : I × J, (m a p : ℝ)) ≤ K) :
    fraction * Fintype.card A * Fintype.card I * Fintype.card J * m₀ / 2 ≤ K := by
  have hbudget' (a : A) (ha : a ∈ good) :
      (∑ p : I × J, average (fun t => |e a p.1 p.2 t|)) ≤
        (Fintype.card (I × J) : ℝ) * ρ / 2 := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ i, ∑ j, average (fun t => |e a i j t|)) ≤ 2 * δ :=
        sum_cell_average_le _ δ (hmeasure a ha)
      _ ≤ _ := by simpa [Fintype.card_prod, Nat.cast_mul, mul_assoc] using hbudget
  have hresult := count_copies_from_error m
    (fun a p => average (fun t => |e a p.1 p.2 t|)) good m₀ ρ fraction K hρ
    (fun _ _ => average_nonneg (fun _ => abs_nonneg _))
    (fun a p => hhard a p.1 p.2) hbudget' hgood hsupport
  simpa [Fintype.card_prod, Nat.cast_mul, mul_assoc] using hresult

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {d : ℕ} {A I J T : Type*}
variable [Fintype A] [Fintype I] [Fintype J] [Fintype T]

def pointNeighborhood (s : Finset (Euclidean d)) (η : ℝ) : Set (Euclidean d) :=
  {y | ∃ p ∈ s, euclideanDistance y p ≤ η}

def farFromInput (s : Finset (Euclidean d)) (η : ℝ) : Set (Euclidean d) :=
  {y | ∀ p ∈ s, η < euclideanDistance y p}

structure GroupGeometry (d : ℕ) (A I J : Type*)
    [Fintype A] [Fintype I] [Fintype J] where
  input : Finset (Euclidean d)
  group : A → I → J → Finset (Euclidean d)
  subset_input : ∀ a i j, group a i j ⊆ input
  covers_input : ∀ p ∈ input, ∃ a i j, p ∈ group a i j
  radius : ℝ
  radius_pos : 0 < radius
  disjoint_neighborhoods : ∀ p q : A × (I × J), p ≠ q →
    Disjoint (pointNeighborhood (group p.1 p.2.1 p.2.2) radius)
      (pointNeighborhood (group q.1 q.2.1 q.2.2) radius)

namespace GroupGeometry

def near (G : GroupGeometry d A I J) (a : A) (i : I) (j : J) : Set (Euclidean d) :=
  pointNeighborhood (G.group a i j) G.radius

def nearMeasure (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d))
    (a : A) (i : I) (j : J) : WeightedPointSet (Euclidean d) := Q.restrict (G.near a i j)

def farMeasure (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d)) :
    WeightedPointSet (Euclidean d) := Q.restrict (farFromInput G.input G.radius)

/-- E_aij(theta), with the circle-realized, unit-weight input group. -/
def projectionError (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d))
    (a : A) (i : I) (j : J) (θ : Euclidean d) : ℝ :=
  (G.nearMeasure Q a i j).sum (absProjection θ) -
    (WeightedPointSet.ofFinset (G.group a i j)).sum (absProjection θ)

def allocation (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d)) :
    RepresentativeAllocation Q A (I × J) where
  sites := fun a p => (G.nearMeasure Q a p.1 p.2).support
  subset_support := by
    intro a p
    exact Finset.filter_subset _ _
  disjoint := by
    intro p q hpq
    apply Finset.disjoint_left.mpr
    intro y hyp hyq
    have hyp' : y ∈ G.near p.1 p.2.1 p.2.2 := (Finset.mem_filter.mp hyp).2
    have hyq' : y ∈ G.near q.1 q.2.1 q.2.2 := (Finset.mem_filter.mp hyq).2
    exact Set.disjoint_left.mp (G.disjoint_neighborhoods p q hpq) hyp' hyq'

/-- A point is far from all input points iff it lies in none of the group
neighborhoods. This relates the restriction to the paper's Q_far. -/
theorem far_iff (G : GroupGeometry d A I J) (y : Euclidean d) :
    y ∈ farFromInput G.input G.radius ↔ ∀ a i j, y ∉ G.near a i j := by
  constructor
  · intro hy a i j hnear
    obtain ⟨p, hp, hdist⟩ := hnear
    exact (not_le.mpr (hy p (G.subset_input a i j hp))) hdist
  · intro hy p hp
    obtain ⟨a, i, j, hgroup⟩ := G.covers_input p hp
    by_contra hn
    exact hy a i j ⟨p, hgroup, le_of_not_gt hn⟩

end GroupGeometry

/-- The proved counting part of Lemma 10.4, with actual Euclidean errors and
support counts. Lemmas 10.2/10.3/10.6 supply the hypotheses in the paper. -/
theorem lemma10_4_counting {r : ℕ} [Nonempty T]
    (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d))
    (embed : EuclideanEmbedding r d)
    (direction : T → Euclidean r) (hunit : ∀ θ, normSq (direction θ) = 1)
    (good : Finset A) (m₀ : ℕ) (ρ δ : ℝ) (hρ : 0 < ρ)
    (hhard : ∀ a i j, (G.nearMeasure Q a i j).supportSize ≤ m₀ →
      ρ ≤ average (fun θ => |G.projectionError Q a i j (embed (direction θ))|))
    (hmeasure : ∀ a ∈ good, ∀ θ : I → Euclidean r,
      (∀ i, normSq (θ i) = 1) → ∀ s : I → Finset J,
      |∑ i, ∑ j ∈ s i, G.projectionError Q a i j (embed (θ i))| ≤ δ)
    (hbudget : 2 * δ ≤ (Fintype.card I : ℝ) * Fintype.card J * ρ / 2)
    (hgood : (9 / 10 : ℝ) * Fintype.card A ≤ (good.card : ℝ)) :
    (1 / 10 : ℝ) * Fintype.card A * Fintype.card I * Fintype.card J * m₀ ≤
      (Q.supportSize : ℝ) := by
  have h := count_from_selected_errors (G.allocation Q).count
    (fun a i j θ => G.projectionError Q a i j (embed (direction θ))) good m₀ ρ δ (9 / 10)
    (Q.supportSize : ℝ) hρ
    (fun a i j hm => hhard a i j hm)
    (fun a ha θ s => hmeasure a ha (fun i => direction (θ i)) (fun i => hunit (θ i)) s)
    hbudget hgood (G.allocation Q).total_count_le
  have hnonneg : (0 : ℝ) ≤ (Fintype.card A : ℝ) * Fintype.card I * Fintype.card J * m₀ :=
    by positivity
  nlinarith

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

structure InterpolationCertificate (α K₀ C : ℝ) (M : ℕ) where
  level : Fin M → ℝ
  coefficient : Fin M → ℝ
  level_lower : ∀ l, K₀ ≤ level l
  level_upper : ∀ l, level l ≤ K₀ * (M : ℝ) ^ 2
  cost_bound : ∑ l, |coefficient l| * level l ^ α ≤ C * K₀ * (M : ℝ) ^ 2
  mass_bound : ∑ l, |coefficient l| ≤ C * K₀ ^ (1 - α) * (M : ℝ) ^ 2
  derivative_bound : ∑ l, |coefficient l| * level l ^ (α - 1) ≤ C * (M : ℝ)
  recovery : ∀ h u : ℝ, 0 ≤ u → |h| ≤ K₀ / 4 → |h - u| ≤ K₀ / 4 →
    |(∑ l, coefficient l * ((level l + h) ^ α - (level l + h - u) ^ α)) - u| ≤
      C * (2 : ℝ) ^ (-(M : ℝ)) * u

/-- Constants are uniform in K0 and M, and may depend only on alpha. -/
def InterpolationAt (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K₀ : ℝ, 0 < K₀ →
    ∀ M : ℕ, 1 ≤ M → Nonempty (InterpolationCertificate α K₀ C M)

def Lemma10_7Statement : Prop := ∀ α : ℝ, 0 < α → InterpolationAt α

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

structure CapacitatedTemplate {d : ℕ} (P : Finset (Euclidean d)) (bound : ℝ) where
  copies : ℕ
  rows : ℕ
  columns : ℕ
  samples : ℕ
  patternDimension : ℕ
  samples_pos : 0 < samples
  geometry : GroupGeometry d (Fin copies) (Fin rows) (Fin columns)
  input_eq : geometry.input = P
  patternEmbedding : EuclideanEmbedding patternDimension d
  direction : Fin samples → Euclidean patternDimension
  unit_direction : ∀ θ, normSq (direction θ) = 1
  threshold : ℕ
  signal : ℝ
  error : ℝ
  signal_pos : 0 < signal
  error_budget : 2 * error ≤ (rows : ℝ) * columns * signal / 2
  numerical_rate : bound ≤ (1 / 10 : ℝ) * copies * rows * columns * threshold

/-- Only the good-copy set and estimates may depend on Q. Geometry, radius,
directions, pattern threshold and all numerical parameters are fixed in model. -/
structure CapacitatedCountingCertificate {d : ℕ} {P : Finset (Euclidean d)} {bound : ℝ}
    (model : CapacitatedTemplate P bound) (Q : WeightedPointSet (Euclidean d)) where
  good : Finset (Fin model.copies)
  good_size : (9 / 10 : ℝ) * model.copies ≤ (good.card : ℝ)
  hardness : ∀ a i j, (model.geometry.nearMeasure Q a i j).supportSize ≤ model.threshold →
    model.signal ≤ average (fun θ =>
      |model.geometry.projectionError Q a i j (model.patternEmbedding (model.direction θ))|)
  measurement : ∀ a ∈ good, ∀ θ : Fin model.rows → Euclidean model.patternDimension,
    (∀ i, normSq (θ i) = 1) → ∀ s : Fin model.rows → Finset (Fin model.columns),
      |∑ i, ∑ j ∈ s i, model.geometry.projectionError Q a i j (model.patternEmbedding (θ i))| ≤ model.error

theorem CapacitatedCountingCertificate.support_bound {d : ℕ}
    {P : Finset (Euclidean d)} {Q : WeightedPointSet (Euclidean d)} {bound : ℝ}
    {model : CapacitatedTemplate P bound} (c : CapacitatedCountingCertificate model Q) :
    bound ≤ (Q.supportSize : ℝ) := by
  letI : Nonempty (Fin model.samples) := ⟨⟨0, model.samples_pos⟩⟩
  have h := lemma10_4_counting model.geometry Q model.patternEmbedding model.direction model.unit_direction c.good
    model.threshold model.signal model.error model.signal_pos c.hardness c.measurement
    (by simpa using model.error_budget) (by simpa using c.good_size)
  exact model.numerical_rate.trans (by simpa using h)

structure CapacitatedInputAnalysis (k : ℕ) (z ε bound : ℝ) where
  dimension : ℕ
  input : Finset (Euclidean dimension)
  mass_large : (k : ℝ) / ε ≤ (input.card : ℝ)
  cutoff : ℕ
  cutoff_le_input : cutoff ≤ input.card
  trivial_size : bound ≤ (cutoff : ℝ)
  model : CapacitatedTemplate input bound
  analyze : ∀ Q : WeightedPointSet (Euclidean dimension),
    IsCapacitatedCoreset (WeightedPointSet.ofFinset input) Q k z ε →
    Q.supportSize < cutoff → Nonempty (CapacitatedCountingCertificate model Q)

theorem CapacitatedInputAnalysis.conclude {k : ℕ} {z ε bound : ℝ}
    (a : CapacitatedInputAnalysis k z ε bound) : CapacitatedHardInstance k z ε bound := by
  refine ⟨a.dimension, a.input, a.mass_large, ?_⟩
  intro Q hcore
  by_cases hs : Q.supportSize < a.cutoff
  · obtain ⟨c⟩ := a.analyze Q hcore hs
    exact c.support_bound
  · exact a.trivial_size.trans (by exact_mod_cast le_of_not_gt hs)

def Parametric10AnalysisAt (z : ℕ) : Prop :=
  ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∃ p : ℕ,
    ∀ k : ℕ, 4 ≤ k → ∀ ε t : ℝ, 0 < ε → ε < 1 / 4 → 2 ≤ t →
      ε * t * logScale k ε ^ (z + 20) ≤ κ →
      Nonempty (CapacitatedInputAnalysis k z ε
        (logLower c p k ε (capacitatedParametricRate z k ε t)))

def Parametric10AnalysisStatement : Prop := ∀ z : ℕ, 1 ≤ z → Parametric10AnalysisAt z

theorem lemma10_4_of_analysis (h : Parametric10AnalysisStatement) : Lemma10_4Statement := by
  intro z hz
  obtain ⟨c, κ, hc, hκ, p, h⟩ := h z hz
  refine ⟨c, κ, hc, hκ, p, ?_⟩
  intro k hk ε t hε₀ hε₁ ht hadmissible
  obtain ⟨a⟩ := h k hk ε t hε₀ hε₁ ht hadmissible
  exact a.conclude

end CapacitatedCoresets
end
end

section

noncomputable section

open scoped BigOperators

namespace CapacitatedCoresets

variable {d r : ℕ} {A I J : Type*} [Fintype A] [Fintype I] [Fintype J]

/-- Lemma 10.2's printed tilde-O bound; disjointness is already part of G. -/
def Lemma10_2At (G : GroupGeometry d A I J) (k z : ℕ)
    (ε t C : ℝ) (logDegree : ℕ) : Prop :=
  ∀ Q : WeightedPointSet (Euclidean d),
    IsCapacitatedCoreset (WeightedPointSet.ofFinset G.input) Q k z ε →
    Q.supportSize < G.input.card →
      (G.farMeasure Q).mass ≤ C * ε * t * G.input.card * logScale k ε ^ logDegree

/-- The more explicit estimate (29), before absorbing logarithmic factors. -/
def LocalizationEstimate29 (G : GroupGeometry d A I J) (k z D : ℕ) (ε t C : ℝ) : Prop :=
  ∀ Q : WeightedPointSet (Euclidean d),
    IsCapacitatedCoreset (WeightedPointSet.ofFinset G.input) Q k z ε →
    Q.supportSize < G.input.card →
      (G.farMeasure Q).mass ≤ C * ε * G.input.card * t * D / G.radius ^ 2

/-- Lemma 10.3, including the quantifier order and the denominator t^(z-1).
Its proof gives logarithmic degree 10. Directions are in the fixed pattern
block, rather than arbitrary ambient directions. -/
def Lemma10_3At (G : GroupGeometry d A I J) (embed : EuclideanEmbedding r d)
    (k z : ℕ) (ε t C : ℝ) : Prop :=
  ∀ Q : WeightedPointSet (Euclidean d),
    IsCapacitatedCoreset (WeightedPointSet.ofFinset G.input) Q k z ε →
    Q.supportSize < G.input.card →
    ∃ good : Finset A, (9 / 10 : ℝ) * Fintype.card A ≤ (good.card : ℝ) ∧
      ∀ a ∈ good, ∀ θ : I → Euclidean r, (∀ i, normSq (θ i) = 1) →
      ∀ selected : I → Finset J,
        |∑ i, ∑ j ∈ selected i, G.projectionError Q a i j (embed (θ i))| ≤
          C * ε * G.input.card * t ^ (1 - (z : ℝ)) * logScale k ε ^ 10

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators

namespace CapacitatedCoresets
open Finset
abbrev GridGroup (B q D : ℕ) := (Fin D → Bool) × Fin q × Fin B
abbrev PatternSite (r : ℕ) (m : (Fin r → Bool) → ℕ) := Σ x : Fin r → Bool, Bool × Fin (m x)
abbrev RealizedGridAxis (B q D r s : ℕ) := GridAxis B q D (r+1) (Fin 2 ⊕ Fin s)

def signedPattern {r : ℕ} (b : Bool) (x : Fin r → Bool) : Fin (r+1) → Bool :=
  Fin.cons b (fun i => if b then x i else !(x i))
def patternTail {r : ℕ} (x : Fin (r+1) → Bool) : Fin r → Bool :=
  fun i => if x 0 then x i.succ else !(x i.succ)

theorem signedPattern_tail {r : ℕ} (x : Fin (r+1) → Bool) :
    signedPattern (x 0) (patternTail x) = x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases h : x 0 <;> simp [signedPattern,patternTail,h]

theorem patternTail_signed {r : ℕ} (b : Bool) (x : Fin r → Bool) :
    patternTail (signedPattern b x) = x := by
  funext i; cases b <;> simp [signedPattern,patternTail]

def gridTupleOf {B q D d : ℕ} (g : GridGroup B q D) (s : Fin d → Bool) : GridTuple B q D d
  | .inl false => g.2.2
  | .inl true => g.2.1
  | .inr (.inl r) => g.1 r
  | .inr (.inr r) => s r
def tupleGroup {B q D d : ℕ} (a : GridTuple B q D d) : GridGroup B q D :=
  ⟨fun r => a (.inr (.inl r)),a (.inl true),a (.inl false)⟩

theorem gridTupleOf_eta {B q D d : ℕ} (a : GridTuple B q D d) :
    gridTupleOf (tupleGroup a) (fun r => a (.inr (.inr r))) = a := by
  funext l; rcases l with b|r|r
  · cases b <;> rfl
  · rfl
  · rfl

def gridPerturbation {B q D r s m : ℕ} (τ : ℝ) (v : Fin m) : RealizedGridAxis B q D r s → ℝ :=
  gridBlocks 0 0 0 0 (Sum.elim (regularCircle τ v) 0)

def gridSite {B q D r s : ℕ} {m : (Fin r → Bool) → ℕ}
    (t ξ τ : ℝ) (g : GridGroup B q D) (v : PatternSite r m) : RealizedGridAxis B q D r s → ℝ :=
  gridIdeal t ξ (gridTupleOf g (signedPattern v.2.1 v.1)) + gridPerturbation τ v.2.2

def gridGroupPoints {B q D r : ℕ} (s : ℕ) (m : (Fin r → Bool) → ℕ)
    (t ξ τ : ℝ) (g : GridGroup B q D) : Finset (Euclidean (Fintype.card (RealizedGridAxis B q D r s))) :=
  univ.image fun v : PatternSite r m => toCoordinates (gridSite t ξ τ g v)

def gridInput {B q D r : ℕ} (s : ℕ) (m : (Fin r → Bool) → ℕ) (t ξ τ : ℝ) :
    Finset (Euclidean (Fintype.card (RealizedGridAxis B q D r s))) :=
  univ.biUnion (gridGroupPoints s m t ξ τ)

theorem gridPerturbation_sq {B q D r s m : ℕ} (τ : ℝ) (v : Fin m) :
    normSq (gridPerturbation (B:=B) (q:=q) (D:=D) (r:=r) (s:=s) τ v) = τ^2 := by
  have he : dot (Sum.elim (regularCircle τ v) (0 : Fin s → ℝ))
      (Sum.elim (regularCircle τ v) (0 : Fin s → ℝ)) = τ^2 := by
    change (∑ i, _) = _
    rw [Fintype.sum_sum_type]
    simpa [normSq,dot] using regularCircle_norm_sq τ v
  simp only [normSq,gridPerturbation,grid_dot,grid_dot_zero,he,zero_add]

def extraAxis {B q D d : ℕ} {E : Type*} (v : E) : GridAxis B q D d E :=
  .inr (.inr (.inr (.inr v)))

theorem gridIdeal_extra {B q D d : ℕ} {E : Type*} (t ξ : ℝ) (a : GridTuple B q D d) (v : E) :
    gridIdeal t ξ a (extraAxis v) = 0 := rfl
theorem gridCenter_extra {B q D d : ℕ} {E : Type*} (T t ξ : ℝ)
    (l : GridFamily D d) (j : GridChoices B q D d l) (v : E) :
    gridCenter T t ξ l j (extraAxis v) = 0 := by
  rcases l with b|r|r
  · cases b <;> rfl
  · rfl
  · rfl

theorem gridPerturbation_orthogonal {B q D r s m : ℕ} (τ : ℝ) (v : Fin m)
    (p : RealizedGridAxis B q D r s → ℝ) (h : ∀ i, p (extraAxis i) = 0) :
    dot p (gridPerturbation τ v) = 0 := by
  unfold dot
  apply sum_eq_zero
  intro i _
  rcases i with b|a|g|d|j
  · exact mul_zero _
  · exact mul_zero _
  · exact mul_zero _
  · exact mul_zero _
  · change p (extraAxis j) * _ = 0
    rw [h,zero_mul]

theorem gridSite_circle_distance {B q D r s : ℕ} {m : (Fin r → Bool) → ℕ}
    (t ξ τ : ℝ) (g : GridGroup B q D) (v : PatternSite r m)
    (c : RealizedGridAxis B q D r s → ℝ) (hc : ∀ i, c (extraAxis i)=0) :
    squaredDistance (gridSite t ξ τ g v) c =
      squaredDistance (gridIdeal t ξ (gridTupleOf g (signedPattern v.2.1 v.1))) c + τ^2 := by
  rw [gridSite,orthogonal_perturbation_distance,gridPerturbation_sq]
  apply gridPerturbation_orthogonal
  intro i
  simp only [Pi.sub_apply,gridIdeal_extra,hc,sub_zero]

theorem gridIdeal_near_input {B q D r : ℕ} (s : ℕ) (m : (Fin r → Bool) → ℕ)
    (hm : ∀ x, 0 < m x) (t ξ τ : ℝ) (hτ : 0 ≤ τ) (a : GridTuple B q D (r+1)) :
    ∃ x ∈ gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ,
      euclideanDistance x (toCoordinates (gridIdeal t ξ a)) = τ := by
  let x : Fin (r+1) → Bool := fun k => a (.inr (.inr k))
  let v : PatternSite r m := ⟨patternTail x, x 0, ⟨0,hm _⟩⟩
  have hv : gridTupleOf (tupleGroup a) (signedPattern v.2.1 v.1) = a :=
    (congrArg (gridTupleOf (tupleGroup a)) (signedPattern_tail x)).trans (gridTupleOf_eta a)
  refine ⟨toCoordinates (gridSite (s:=s) t ξ τ (tupleGroup a) v), ?_, ?_⟩
  · exact mem_biUnion.mpr ⟨_,mem_univ _,mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩
  · rw [euclideanDistance, squaredDistance_toCoordinates,
      gridSite_circle_distance _ _ _ _ _ _ (gridIdeal_extra _ _ _), hv]
    simp [squaredDistance,Real.sqrt_sq hτ]

end CapacitatedCoresets

namespace CapacitatedCoresets
open Finset

theorem weighted_sum_congr {X : Type*} (P : WeightedPointSet X) {f g : X → ℝ}
    (h : ∀ x ∈ P.support, f x = g x) : P.sum f = P.sum g := by
  apply sum_congr rfl
  intro x hx
  rw [h x hx]

/-- Realizing a family's heights gives an actual zero-price query on the
common data hyperplane. The coreset hypothesis allows any family of size at most k. -/
theorem familyRadius_comparison {N k : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    {P Q : WeightedPointSet (Euclidean N)} (z ε : ℝ) (hz : 0 ≤ z) (he : 0 < ε)
    (h₁ : ε < 1) (hc : IsCapacitatedCoreset P Q k z ε) (hcard : Fintype.card J ≤ k)
    (c : J → Euclidean N) (h : ℝ) (e : Euclidean N) (he₁ : normSq e = 1)
    (hcₑ : ∀ i, dot (c i) e = 0) (hP : ∀ x ∈ P.support, dot x e=0)
    (hQ : ∀ x ∈ Q.support, dot x e=0) :
    let g := fun x => (finiteMin (fun j => liftedRadius x (c j) h))^z
    |Q.sum g-P.sum g| ≤ ε*P.sum g := by
  classical
  let C : Fin (Fintype.card J) → Euclidean N := fun i => c ((Fintype.equivFin J).symm i) + h • e
  let g := fun x => (finiteMin (fun j => liftedRadius x (c j) h))^z
  have hd (x : Euclidean N) (hx : dot x e=0) (j : J) :
      euclideanDistance x (c j+h•e) = liftedRadius x (c j) h := by
    unfold euclideanDistance liftedRadius
    congr 1
    rw [squaredDistance_eq, squaredDistance_eq, normSq_add,normSq_smul,dot_smul_right,
      dot_add_right,dot_smul_right,hcₑ,he₁,hx]
    ring
  have hfun (x : Euclidean N) (hx : dot x e=0) :
      finiteMin (euclideanCost z C x) = g x := by
    let f := fun j => liftedRadius x (c j) h
    have hf (j : J) : 0 ≤ f j := Real.sqrt_nonneg _
    have hmin : 0 ≤ finiteMin f := le_finiteMin _ _ hf
    have hterm (i : Fin (Fintype.card J)) :
        euclideanCost z C x i = (f ((Fintype.equivFin J).symm i))^z := by
      exact congrArg (fun v : ℝ => v^z) (hd x hx _)
    obtain ⟨j,hj⟩ := finiteMin_attained f
    apply le_antisymm
    · apply (finiteMin_le _ ((Fintype.equivFin J) j)).trans
      rw [hterm, Equiv.symm_apply_apply, hj]
    · apply le_finiteMin
      intro i
      rw [hterm]
      exact Real.rpow_le_rpow hmin (finiteMin_le _ _) hz
  have hcomp := localization_nearest_comparison he h₁ hc Fintype.card_pos hcard C
  simpa only [weighted_sum_congr P (fun x hx => hfun x (hP x hx)),
    weighted_sum_congr Q (fun x hx => hfun x (hQ x hx))] using hcomp

def gridReserve {B q D r s : ℕ} (v : Fin s → ℝ) : RealizedGridAxis B q D r s → ℝ :=
  gridBlocks 0 0 0 0 (Sum.elim 0 v)

theorem gridReserve_dot {B q D r s : ℕ} (v : Fin s → ℝ) (x : RealizedGridAxis B q D r s → ℝ) :
    dot (gridReserve v) x = dot v (fun i => x (extraAxis (.inr i))) := by
  simp [dot,gridReserve,gridBlocks,extraAxis,Fintype.sum_sum_type]

theorem grid_reserve_direction {B q D r s : ℕ} (m : (Fin r → Bool) → ℕ) (t ξ τ T : ℝ)
    (Q : WeightedPointSet (Euclidean (Fintype.card (RealizedGridAxis B q D r s)))) (hQ : Q.supportSize < s) :
    ∃ e, normSq e = 1 ∧ (∀ x ∈ gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ, dot x e=0) ∧
      (∀ y ∈ Q.support, dot y e=0) ∧
      ∀ (l : GridFamily D (r+1)) (j : GridChoices B q D (r+1) l),
        dot (toCoordinates (gridCenter (E:=Fin 2 ⊕ Fin s) T t ξ l j)) e=0 := by
  classical
  let v (y : Q.support) (i : Fin s) := fromCoordinates (V:=RealizedGridAxis B q D r s) y.1 (extraAxis (.inr i))
  obtain ⟨e,he,horth⟩ := exists_unit_orthogonal v (by simpa [WeightedPointSet.supportSize] using hQ)
  refine ⟨toCoordinates (gridReserve e), ?_, ?_, ?_, ?_⟩
  · rw [normSq_toCoordinates]
    change dot (gridReserve e) (gridReserve e) = _
    rw [gridReserve_dot]
    exact he
  · intro x hx
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    rw [dot_toCoordinates, dot_comm,gridReserve_dot]
    simp [dot,gridSite,gridIdeal,gridPerturbation,gridBlocks,extraAxis]
  · intro y hy
    rw [dot_comm,dot_toCoordinates_left,gridReserve_dot]
    exact horth ⟨y,hy⟩
  · intro l j
    rw [dot_toCoordinates,dot_comm,gridReserve_dot]
    simp [dot, gridCenter_extra]

end CapacitatedCoresets

namespace CapacitatedCoresets
open Finset

private theorem two_coordinates_lower {I : Type*} [Fintype I] (x y : I → ℝ)
    (i j : I) (h : i ≠ j) :
    (x i-y i)^2 + (x j-y j)^2 ≤ squaredDistance x y := by
  classical
  calc
    _ = ∑ k ∈ ({i,j}:Finset I), (x k-y k)^2 := by simp [h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Distinct triples have the group separation quoted after (29),
including after the distinct-site circle realization. -/
theorem gridSite_separation {B q D r s : ℕ} [NeZero D] {m : (Fin r → Bool) → ℕ}
    (t ξ τ : ℝ) (ht : 2 ≤ t) (g h : GridGroup B q D) (hne : g ≠ h)
    (v w : PatternSite r m) :
    min 2 (4 / (D:ℝ)) ≤ squaredDistance (gridSite (s:=s) t ξ τ g v) (gridSite t ξ τ h w) := by
  let x := gridSite (s:=s) t ξ τ g v
  let y := gridSite (s:=s) t ξ τ h w
  change _ ≤ squaredDistance x y
  by_cases hb : g.2.2 = h.2.2
  · by_cases hi : g.2.1 = h.2.1
    · have ha : g.1 ≠ h.1 := fun e => hne (Prod.ext e (Prod.ext hi hb))
      obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
      let i : RealizedGridAxis B q D r s := .inr (.inr (.inl j))
      apply (min_le_right _ _).trans
      have hc : (x i-y i)^2 ≤ squaredDistance x y :=
        single_le_sum (fun k _ => sq_nonneg (x k-y k)) (mem_univ i)
      have he : (x i-y i)^2 = 4/(D:ℝ) := by
        change (gridSigns g.1 1 j+0-(gridSigns h.1 1 j+0))^2 = _
        cases hp : g.1 j <;> cases hq : h.1 j <;> simp_all only [gridSigns,cubeSign,
          Bool.false_eq_true,if_false,if_true,add_zero,one_mul]
        all_goals first | exact False.elim (hj rfl) | rw [← sub_div,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)] <;> norm_num
      exact he ▸ hc
    · let i : RealizedGridAxis B q D r s := .inr (.inl g.2.1)
      let j : RealizedGridAxis B q D r s := .inr (.inl h.2.1)
      have hpair := two_coordinates_lower x y i j (by simpa [i,j] using hi)
      change (spike g.2.1 1 g.2.1+0-(spike h.2.1 1 g.2.1+0))^2 +
        (spike g.2.1 1 h.2.1+0-(spike h.2.1 1 h.2.1+0))^2 ≤ _ at hpair
      apply (min_le_left _ _).trans
      norm_num [spike,hi,Ne.symm hi] at hpair
      exact hpair
  · let i : RealizedGridAxis B q D r s := .inl g.2.2
    let j : RealizedGridAxis B q D r s := .inl h.2.2
    have hpair := two_coordinates_lower x y i j (by simpa [i,j] using hb)
    change (spike g.2.2 t g.2.2+0-(spike h.2.2 t g.2.2+0))^2 +
      (spike g.2.2 t h.2.2+0-(spike h.2.2 t h.2.2+0))^2 ≤ _ at hpair
    simp only [spike,if_pos rfl,if_neg hb,if_neg (Ne.symm hb),add_zero,sub_zero,
      zero_sub,neg_sq,ite_true] at hpair
    apply (min_le_left _ _).trans
    nlinarith only [hpair,mul_nonneg (by linarith : 0 ≤ t-2) (by linarith : 0 ≤ t+2)]

def gridGeometry {B q D r : ℕ} [NeZero D] (s : ℕ) (m : (Fin r → Bool) → ℕ)
    (t ξ τ η : ℝ) (ht : 2 ≤ t) (hη : 0 < η)
    (hsep : (2*η)^2 < min 2 (4/(D:ℝ))) :
    GroupGeometry (Fintype.card (RealizedGridAxis B q D r s)) (Fin D → Bool) (Fin q) (Fin B) where
  input := gridInput s m t ξ τ
  group a i j := gridGroupPoints s m t ξ τ (a,i,j)
  subset_input a i j p hp := mem_biUnion.mpr ⟨_,mem_univ (a,i,j),hp⟩
  covers_input p hp := by
    obtain ⟨⟨a,i,j⟩,_,h⟩ := mem_biUnion.mp hp
    exact ⟨a,i,j,h⟩
  radius := η
  radius_pos := hη
  disjoint_neighborhoods g h hne := by
    apply Set.disjoint_left.mpr
    rintro x ⟨p,hp,hxp⟩ ⟨p',hp',hxp'⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    obtain ⟨w,_,rfl⟩ := mem_image.mp hp'
    have htriangle := euclideanDistance_triangle (toCoordinates (gridSite (s:=s) t ξ τ g v))
      x (toCoordinates (gridSite t ξ τ h w))
    rw [euclideanDistance_comm _ x] at htriangle
    have hd : euclideanDistance (toCoordinates (gridSite (s:=s) t ξ τ g v))
        (toCoordinates (gridSite t ξ τ h w)) ≤ 2*η := by linarith
    have hsq := pow_le_pow_left₀ (euclideanDistance_nonneg _ _) hd 2
    rw [euclideanDistance,squaredDistance_toCoordinates,Real.sq_sqrt (squaredDistance_nonneg _ _)] at hsq
    exact hsep.not_ge ((gridSite_separation t ξ τ ht g h hne v w).trans hsq)

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
/-- Cardinality of each family in the localization table. -/
private theorem gridFamily_card_bound {B q D d k : ℕ} (hb : B ≤ k) (hq : q ≤ k)
    (hk : 2 ≤ k) (l : GridFamily D d) : Fintype.card (GridChoices B q D d l) ≤ k := by
  rcases l with b|r|s
  · cases b
    · simpa [GridChoices] using hb
    · simpa [GridChoices] using hq
  · simpa [GridChoices] using hk
  · simpa [GridChoices] using hk

/-- Equation (29) for the realized grid, against arbitrary nonnegative weighted
coresets, with the finite support cutoff needed for the reserved direction. -/
theorem grid_localization_29 {B q D r k s : ℕ} [NeZero B] [NeZero q] [NeZero D]
    (m : (Fin r → Bool) → ℕ) (hm : ∀ x, 0 < m x)
    (ε t ξ τ η z : ℝ) (he : 0 < ε) (he₁ : ε < 1) (ht : 2 ≤ t)
    (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hξd : ξ*Real.sqrt (r+1:ℕ) ≤ 1)
    (hτ : 0 ≤ τ) (hτη : τ ≤ η/4) (hτε : τ^2 ≤ ε) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hz : 1 ≤ z) (hb : B ≤ k) (hq : q ≤ k) (hk : 2 ≤ k)
    (Q : WeightedPointSet (Euclidean (Fintype.card (RealizedGridAxis B q D r s))))
    (hc : IsCapacitatedCoreset (WeightedPointSet.ofFinset (gridInput s m t ξ τ)) Q k z ε)
    (hs : Q.supportSize < s) :
    (Q.restrict (farFromInput (gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ) η)).mass ≤
      (100*(2^z+300)) * ε * (gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ).card *
        t * D / η^2 := by
  classical
  let S := gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ
  let P := WeightedPointSet.ofFinset S
  let T := gridLocalizationT D (r+1) t ξ
  let w := gridWeight (D:=D) (d:=r+1) T ξ
  let ρ := gridRadius (D:=D) (d:=r+1) T t ξ
  let height := @gridHeight D (r+1)
  let c (l : GridFamily D (r+1)) (j : GridChoices B q D (r+1) l) :=
    toCoordinates (gridCenter (E:=Fin 2 ⊕ Fin s) T t ξ l j)
  let p (a : GridTuple B q D (r+1)) := toCoordinates (gridIdeal (E:=Fin 2 ⊕ Fin s) t ξ a)
  let g l y := (familyRadius c height l y)^z
  let δ y := finiteMin (fun a => euclideanDistance y (p a))
  have ht₀ : 0 < t := by linarith
  have hT : 0 < T := by dsimp [T,gridLocalizationT]; positivity
  have hw := grid_weight_nonneg (D:=D) (d:=r+1) t ξ ht hξ
  have hw₀ : 1/2 ≤ w (.inl false) := by
    rw [show w (.inl false) = 1-1/(8*t) from grid_base_weight _ _ ht hξ]
    have h := (div_le_iff₀ (by positivity : 0 < 8*t)).2 (show 1 ≤ (1/2)*(8*t) by linarith)
    linarith
  have hwSum := grid_weight_sum (D:=D) (d:=r+1) T ξ hT
  obtain ⟨hr,hr₀,_⟩ := gridRadius_bounds (D:=D) (d:=r+1) t ξ ht hξ hξ₁
  have hrad (a : GridTuple B q D (r+1)) (l : GridFamily D (r+1)) :
      liftedRadius (p a) (c l (a l)) (height l) = ρ l := by
    simpa only [p,c,height,liftedRadius,squaredDistance_toCoordinates] using
      gridRadius_realized (E:=Fin 2 ⊕ Fin s) T t ξ a l
  have hcomparison l : |Q.sum (g l)-P.sum (g l)| ≤ ε*P.sum (g l) := by
    obtain ⟨e,he₀,hP,hQ,hec⟩ := grid_reserve_direction m t ξ τ T Q hs
    exact familyRadius_comparison z ε (by linarith) he he₁ hc (gridFamily_card_bound hb hq hk l)
      (c l) (height l) e he₀ (hec l) (by simpa [P,S] using hP) hQ
  have hcircle l y (hy : y ∈ P.support) : ∃ R : ℝ, 0 ≤ R ∧ R^2 ≤ (ρ l)^2+τ^2 ∧ g l y ≤ R^z := by
    change y ∈ (WeightedPointSet.ofFinset S).support at hy
    rw [WeightedPointSet.ofFinset_support] at hy
    obtain ⟨group,_,hg⟩ := mem_biUnion.mp hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    let a := gridTupleOf group (signedPattern v.2.1 v.1)
    let y := toCoordinates (gridSite (s:=s) t ξ τ group v)
    let R := liftedRadius y (c l (a l)) (height l)
    refine ⟨R, Real.sqrt_nonneg _, ?_, ?_⟩
    · have hid := liftedRadius_sq (p a) (c l (a l)) (height l)
      rw [hrad] at hid
      change (ρ l)^2 = squaredDistance (toCoordinates _) (toCoordinates _) + _ at hid
      rw [squaredDistance_toCoordinates] at hid
      change liftedRadius (toCoordinates _) (toCoordinates _) _ ^ 2 ≤ _
      rw [liftedRadius_sq,squaredDistance_toCoordinates,gridSite_circle_distance _ _ _ _ _ _
        (gridCenter_extra _ _ _ _ _)]
      linarith only [hid]
    · apply Real.rpow_le_rpow _ (finiteMin_le _ (a l)) (by linarith)
      exact le_finiteMin _ _ fun _ => Real.sqrt_nonneg _
  have hg y : z/48*min ((δ y)^2) (δ y) ≤ queryPotential (fun l => w l * ρ l^(2-z)) g
      (fun l => (ρ l)^z) y := by
    apply localizationPotential_growth (.inl false) c height w ρ p z hz hw hw₀ hwSum
      (fun l => lt_of_lt_of_le zero_lt_one (hr l)) hr₀ rfl _ hrad y
    intro a i
    exact grid_barycenter T t ξ hT (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hw₀) a _
  have hfar y (hy : y ∈ farFromInput S η) : 3*η/4 ≤ δ y := by
    apply le_finiteMin
    intro a
    obtain ⟨x,hx,hd⟩ := gridIdeal_near_input (B:=B) (q:=q) (D:=D) s m hm t ξ τ hτ a
    have hyx := hy x hx
    have htri := euclideanDistance_triangle y (p a) x
    rw [euclideanDistance_comm (p a) x] at htri
    change euclideanDistance x (p a)=τ at hd
    linarith
  have h := localization_mass_from_growth P Q (farFromInput S η) δ w ρ g z ε η τ hz he he₁.le hη hη₁
    hτε hc.1 hwSum hw hr hcomparison hcircle (fun _ => le_finiteMin _ _ fun _ => Real.sqrt_nonneg _)
    (fun y _ => hfar y) (fun y _ => hg y)
  have hn : P.mass = S.card := WeightedPointSet.ofFinset_mass S
  rw [hn] at h
  have hn₀ : 0 ≤ ε * (S.card:ℝ) := by positivity
  have hz₀ : 0 < z := by linarith
  have hD : (1:ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne D)
  have htD : 2 ≤ t*(D:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hD ht₀.le]
  have hbudget := grid_radii_budget D (r+1) t ξ ht hξ hξ₁ hξd
  have hcost : 2*(2^z-1) + ∑ l, w l*ρ l^2 ≤ (2^z+300)*(t*D) := by
    change ∑ l, w l*ρ l^2 ≤ 300*t*D at hbudget
    nlinarith only [hbudget,mul_le_mul_of_nonneg_left htD (by positivity : 0 ≤ (2:ℝ)^z)]
  apply h.trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have ha := mul_le_mul_of_nonneg_left hcost hn₀
  have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg η)
  have hbig : 0 ≤ ε * S.card * ((2:ℝ)^z+300) * (t*D) * η^2 := by positivity
  change _ ≤ 100*(2^z+300)*ε*(S.card:ℝ)*t*D*(z/48*(3*η/4)^2)
  nlinarith only [hb,hbig,mul_nonneg (sub_nonneg.mpr hz) hbig]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
theorem gridSite_injective_group {B q D r s : ℕ} {m : (Fin r → Bool) → ℕ}
    (t ξ τ : ℝ) (hξ : 0 < ξ) (hτ : 0 < τ) (g : GridGroup B q D) :
    Function.Injective (gridSite (s:=s) (m:=m) t ξ τ g) := by
  rintro ⟨x,b,i⟩ ⟨y,c,j⟩ he
  have hd : 0 < Real.sqrt (r+1:ℕ) := by positivity
  have hxy : signedPattern b x = signedPattern c y := by
    funext k
    have h := congrFun he (.inr (.inr (.inr (.inl k))))
    change ξ*cubeSign (signedPattern b x k)/Real.sqrt (r+1:ℕ)+0 =
      ξ*cubeSign (signedPattern c y k)/Real.sqrt (r+1:ℕ)+0 at h
    apply cubeSign_injective
    simp only [add_zero,div_left_inj' hd.ne',mul_right_inj' hξ.ne'] at h
    exact h
  have htail := congrArg patternTail hxy
  rw [patternTail_signed,patternTail_signed] at htail
  subst y
  have hbc := congrFun hxy 0
  change b= c at hbc
  subst c
  have hij : i= j := by
    apply regularCircle_injective _ _ hτ
    funext u
    have h := congrFun he (extraAxis (.inl u))
    change 0 + regularCircle τ i u = 0+regularCircle τ j u at h
    simpa using h
  subst j
  rfl

def gridIndexCount (B q D r : ℕ) (m : (Fin r → Bool) → ℕ) :=
  Fintype.card (GridGroup B q D × PatternSite r m)

theorem gridInput_eq_image {B q D r : ℕ} (s : ℕ) (m : (Fin r → Bool) → ℕ) (t ξ τ : ℝ) :
    gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ =
      univ.image (fun x : GridGroup B q D × PatternSite r m =>
        toCoordinates (gridSite (s:=s) t ξ τ x.1 x.2)) := by
  ext p
  simp only [gridInput,mem_biUnion,mem_univ,true_and,gridGroupPoints,mem_image,Prod.exists]

theorem gridInput_card {B q D r : ℕ} [NeZero D] (s : ℕ) (m : (Fin r → Bool) → ℕ)
    (t ξ τ : ℝ) (ht : 2 ≤ t) (hξ : 0 < ξ) (hτ : 0 < τ) :
    (gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ).card = gridIndexCount B q D r m := by
  classical
  rw [gridInput_eq_image,card_image_of_injective]
  · exact card_univ
  · rintro ⟨g,v⟩ ⟨h,w⟩ he
    have he' := toCoordinates_injective he
    change gridSite (s:=s) t ξ τ g v = gridSite t ξ τ h w at he'
    have hgroup : g= h := by
      by_contra hn
      have h := gridSite_separation (s:=s) t ξ τ ht g h hn v w
      rw [he'] at h
      simp only [squaredDistance,sub_self,zero_pow (by decide : 2≠0),sum_const_zero] at h
      have hd : (0:ℝ)< D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
      exact h.not_gt (lt_min (by norm_num) (by positivity))
    subst h
    exact Prod.ext rfl (gridSite_injective_group t ξ τ hξ hτ g he')

theorem gridGroupPoints_card {B q D r : ℕ} (s : ℕ) (m : (Fin r → Bool) → ℕ)
    (t ξ τ : ℝ) (hξ : 0 < ξ) (hτ : 0 < τ) (g : GridGroup B q D) :
    (gridGroupPoints s m t ξ τ g).card = 2*∑ x, m x := by
  rw [gridGroupPoints,card_image_of_injective,card_univ]
  rotate_left
  · exact toCoordinates_injective.comp (gridSite_injective_group t ξ τ hξ hτ g)
  simp [PatternSite,Fintype.card_sigma,Fintype.card_prod,mul_sum]

theorem gridIndexCount_eq (B q D r : ℕ) (m : (Fin r → Bool) → ℕ) :
    gridIndexCount B q D r m = 2^D*q*B*(2*∑ x, m x) := by
  simp [gridIndexCount,GridGroup,PatternSite,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_pi,mul_sum,mul_assoc]

end CapacitatedCoresets

namespace CapacitatedCoresets
open Finset

def gridNeighborhoodRadius (D d M : ℕ) (κ : ℝ) := κ/((D:ℝ)*M*(d:ℝ)^2)

theorem gridNeighborhood_bounds {D d M : ℕ} [NeZero D] [NeZero d] [NeZero M]
    (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ ≤ 1/4) :
    let η := gridNeighborhoodRadius D d M κ
    0 < η ∧ η ≤ 1 ∧ (2*η)^2 < min 2 (4/(D:ℝ)) := by
  have hpos (n : ℕ) [NeZero n] : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hD := hpos D
  have hd := hpos d
  have hM := hpos M
  let η := gridNeighborhoodRadius D d M κ
  have hη : 0 < η := by dsimp [η,gridNeighborhoodRadius]; positivity
  have hden : 1 ≤ (M:ℝ)*(d:ℝ)^2 := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hd)
  have hprod : η*(D:ℝ) ≤ 1/4 := by
    change κ/((D:ℝ)*M*d^2)*D ≤ _
    field_simp
    linarith only [hden,hκ₁]
  have hη' : η ≤ 1/4 := by nlinarith only [hprod,mul_le_mul_of_nonneg_left hD hη.le]
  refine ⟨hη,by linarith,lt_min ?_ ?_⟩
  · nlinarith only [pow_le_pow_left₀ hη.le hη' 2]
  · apply (lt_div_iff₀ (by linarith : 0 < (D:ℝ))).2
    nlinarith only [mul_le_mul_of_nonneg_right hprod hη.le,hη']

/-- The radius and the distinct unweighted input are fixed before the coreset. -/
def section10GridGeometry {B q D r M : ℕ} [NeZero D] [NeZero M]
    (m : (Fin r → Bool) → ℕ) (t ξ τ κ : ℝ) (ht : 2 ≤ t)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1/4) :=
  gridGeometry (B:=B) (q:=q) (gridIndexCount B q D r m + 1) m t ξ τ
    (gridNeighborhoodRadius D (r+1) M κ) ht
    (gridNeighborhood_bounds κ hκ hκ₁).1 (gridNeighborhood_bounds κ hκ hκ₁).2.2

/-- Lemma 10.2 for the choices from (23). Its explicit logarithmic degree is
9, from D³ M² d⁴. The constant is independent of k, ε, t and the coreset. -/
theorem lemma10_2 {B q D r M k z : ℕ} [NeZero B] [NeZero q] [NeZero D] [NeZero M]
    (m : (Fin r → Bool) → ℕ) (hm : ∀ x, 0 < m x) (t ε ξ τ κ K : ℝ)
    (hk : 2 ≤ k) (hB : B ≤ k) (hq : q ≤ k) (hz : 1 ≤ z) (ht : 2 ≤ t)
    (he : 0 < ε) (he₁ : ε < 1) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hξd : ξ*Real.sqrt (r+1:ℕ) ≤ 1)
    (hτ : 0 < τ) (hτε : τ^2 ≤ ε) (hτη : τ ≤ gridNeighborhoodRadius D (r+1) M κ /4)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1/4) (hK : 0 < K)
    (hD : (D:ℝ) ≤ K*logScale k ε) (hd : ((r+1:ℕ):ℝ) ≤ K*logScale k ε)
    (hM : (M:ℝ) ≤ K*logScale k ε) :
    let G := section10GridGeometry (B:=B) (q:=q) (D:=D) (M:=M) m t ξ τ κ ht hκ hκ₁
    LocalizationEstimate29 G k z D ε t (100*(2^(z:ℝ)+300)) ∧
    Lemma10_2At G k z ε t (100*(2^(z:ℝ)+300)*K^9/κ^2) 9 := by
  let n := gridIndexCount B q D r m
  let G := section10GridGeometry (B:=B) (q:=q) (D:=D) (M:=M) m t ξ τ κ ht hκ hκ₁
  let η := gridNeighborhoodRadius D (r+1) M κ
  let C := 100*((2:ℝ)^(z:ℝ)+300)
  obtain ⟨hη,hη₁,_⟩ := gridNeighborhood_bounds (D:=D) (d:=r+1) (M:=M) κ hκ hκ₁
  have h29 : LocalizationEstimate29 G k z D ε t C := by
    intro Q hcore hsize
    have hcut : Q.supportSize < n+1 := by
      have hn : G.input.card = n := gridInput_card _ _ _ _ _ ht hξ hτ
      omega
    exact grid_localization_29 m hm ε t ξ τ η z he he₁ ht hξ.le hξ₁ hξd hτ.le hτη hτε
      hη hη₁ (by exact_mod_cast hz) hB hq hk Q hcore hcut
  refine ⟨h29,?_⟩
  intro Q hcore hsize
  apply (h29 Q hcore hsize).trans
  let L := logScale k ε
  have hL : 0 < L := logScale_pos k (by omega) ε he he₁.le
  have hfac : (D:ℝ)^3*(M:ℝ)^2*((r+1:ℕ):ℝ)^4 ≤ K^9*L^9 := by
    calc
      _ ≤ (K*L)^3*(K*L)^2*(K*L)^4 := by gcongr
      _ = _ := by ring
  have hn : 0 ≤ C*ε*(G.input.card:ℝ)*t := by dsimp [C]; positivity
  change C*ε*(G.input.card:ℝ)*t*D/η^2 ≤ C*K^9/κ^2 * ε*t*G.input.card*L^9
  have hDr : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hMr : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  calc
    _ = (C*ε*(G.input.card:ℝ)*t/κ^2) * ((D:ℝ)^3*(M:ℝ)^2*((r+1:ℕ):ℝ)^4) := by
      dsimp only [η,gridNeighborhoodRadius]
      field_simp <;> ring
    _ ≤ (C*ε*(G.input.card:ℝ)*t/κ^2) * (K^9*L^9) :=
      mul_le_mul_of_nonneg_left hfac (div_nonneg hn (sq_nonneg _))
    _ = _ := by ring

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}
abbrev MeasureSpace (B q D r s : ℕ) := RealizedGridAxis B q D r s → ℝ

def measurementPattern (θ : Fin (r+1) → ℝ) : MeasureSpace B q D r s :=
  gridBlocks 0 0 0 θ 0

def measurementEmbedding (B q D r s : ℕ) :
    EuclideanEmbedding (r+1) (Fintype.card (RealizedGridAxis B q D r s)) where
  toFun θ := toCoordinates (measurementPattern θ)
  map_add := by
    intro θ ψ
    funext i
    change measurementPattern (θ+ψ) _ = measurementPattern θ _ + measurementPattern ψ _
    rcases (Fintype.equivFin (RealizedGridAxis B q D r s)).symm i with b|row|c|j|v <;>
      simp [measurementPattern,gridBlocks]
  map_smul := by
    intro a θ
    funext i
    simp only [toCoordinates, Pi.smul_apply, smul_eq_mul]
    rcases (Fintype.equivFin (RealizedGridAxis B q D r s)).symm i with b|row|c|j|v <;>
      simp [measurementPattern,gridBlocks]
  normSq_map := by
    intro θ
    rw [normSq_toCoordinates]
    simp [normSq,measurementPattern,grid_dot,grid_dot_zero]

def measurementColumn (S : Finset (Fin B)) (j : Fin B) : ℝ := if j ∈ S then 1/16 else -(1/16)
def measurementBase (t : ℝ) (j : Fin B) : MeasureSpace B q D r s := gridBlocks (spike j t) 0 0 0 0
def measurementCopy (t : ℝ) (a : Fin D → Bool) : MeasureSpace B q D r s :=
  gridBlocks 0 0 ((128*t*D) • gridSigns a 1) 0 0
def measurementRow (t : ℝ) (a : Fin D → Bool) (S : Finset (Fin B)) (i : Fin q)
    (v : Fin (r+1) → ℝ) : MeasureSpace B q D r s :=
  gridBlocks (measurementColumn S) (spike i t) ((128*t*D) • gridSigns a 1) v 0

def measurementCopyNorm (K t r₂ : ℝ) (D : ℕ) := K-(t^2+r₂)+256*t*D
def measurementRowNorm (K t r₂ : ℝ) (D : ℕ) := measurementCopyNorm K t r₂ D+(2+1/16)*t
def measurementSquare {V : Type*} [Fintype V] (y c : V → ℝ) (N : ℝ) := normSq y+N-2*dot y c

private theorem measurementColumn_sq (S : Finset (Fin B)) :
    dot (measurementColumn S) (measurementColumn S) = (B:ℝ)/256 := by
  have h (i : Fin B) : measurementColumn S i * measurementColumn S i = 1/256 := by
    unfold measurementColumn
    split <;> norm_num
  unfold dot
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem measurementCopy_normSq [NeZero D] (t : ℝ) (a : Fin D → Bool) :
    normSq (measurementCopy (B:=B) (q:=q) (r:=r) (s:=s) t a) = (128*t*D)^2 := by
  simp [normSq,measurementCopy,grid_dot,grid_dot_zero,dot_smul_left,dot_smul_right,gridSigns_norm_sq]
  ring

theorem measurementRow_normSq [NeZero D] (t : ℝ) (a : Fin D → Bool) (S : Finset (Fin B))
    (i : Fin q) (v : Fin (r+1) → ℝ) :
    normSq (measurementRow (s:=s) t a S i v) =
      (B:ℝ)/256+t^2+(128*t*D)^2+normSq v := by
  simp only [normSq,measurementRow,grid_dot,grid_dot_zero,measurementColumn_sq,spike_norm_sq,
    dot_smul_left,dot_smul_right,gridSigns_norm_sq,one_pow,mul_one]
  ring

/-- The projections and squared norms in (30) admit actual heights once
the squared-distance level exceeds the largest projected squared norm. -/
theorem measurementHeight_bounds [NeZero D] (t K r₂ : ℝ) (ht : 2 ≤ t)
    (hB : (B:ℝ) ≤ t^2) (hr : r₂ ≤ 4)
    (hK : 20000*t^2*(D:ℝ)^2 ≤ K) (a : Fin D → Bool)
    (S : Finset (Fin B)) (i : Fin q) (v : Fin (r+1) → ℝ) (hv : normSq v ≤ t^2) :
    normSq (measurementCopy (B:=B) (q:=q) (r:=r) (s:=s) t a) ≤ measurementCopyNorm K t r₂ D ∧
    normSq (measurementRow (s:=s) t a S i v) ≤ measurementRowNorm K t r₂ D := by
  have hD : (1:ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hratio : 1 ≤ (D:ℝ)^2 := one_le_pow₀ hD
  have hb := mul_le_mul_of_nonneg_left hratio (sq_nonneg t)
  have hfour : 4 ≤ t^2 := by nlinarith [sq_nonneg (t-2)]
  have hpos : 0 ≤ t*(D:ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg D)
  rw [measurementCopy_normSq,measurementRow_normSq]
  unfold measurementRowNorm measurementCopyNorm
  constructor <;> nlinarith only [hK,hB,hr,hv,hb,hfour,hpos,ht]

private theorem measurementDot_site {m : (Fin r → Bool) → ℕ} (g : GridGroup B q D)
    (v : PatternSite r m) (t ξ τ : ℝ) (b : Fin B → ℝ) (i : Fin q → ℝ)
    (a : Fin D → ℝ) (w : Fin (r+1) → ℝ) :
    dot (gridSite (s:=s) t ξ τ g v) (gridBlocks b i a w 0) =
      t*b g.2.2+i g.2.1+dot (gridSigns g.1 1) a+dot (gridSigns (signedPattern v.2.1 v.1) ξ) w := by
  have hb := dot_comm (spike g.2.2 t) b
  have hi := dot_comm (spike g.2.1 1) i
  rw [dot_spike_right] at hb hi
  simp only [gridSite,dot_add_left,gridPerturbation,gridIdeal,gridTupleOf,grid_dot,grid_dot_zero]
  have hzero {I : Type} [Fintype I] (x : I → ℝ) : dot 0 x = 0 := by simp [dot]
  simp only [hzero,add_zero,zero_add,hb,hi,mul_one]
  ring

theorem measurementSite_normSq [NeZero D] {m : (Fin r → Bool) → ℕ} (g : GridGroup B q D)
    (v : PatternSite r m) (t ξ τ : ℝ) :
    normSq (gridSite (s:=s) t ξ τ g v) = t^2+(2+ξ^2+τ^2) := by
  have ho := gridPerturbation_orthogonal (B:=B) (q:=q) (D:=D) (r:=r) (s:=s) τ v.2.2
    (gridIdeal t ξ (gridTupleOf g (signedPattern v.2.1 v.1))) (gridIdeal_extra _ _ _)
  rw [gridSite,normSq_add,gridIdeal_norm_sq,gridPerturbation_sq,ho]
  ring

theorem measurementCopy_square [NeZero D] {m : (Fin r → Bool) → ℕ} (g : GridGroup B q D)
    (v : PatternSite r m) (a : Fin D → Bool) (K t ξ τ : ℝ) :
    measurementSquare (gridSite (s:=s) t ξ τ g v) (measurementCopy t a)
      (measurementCopyNorm K t (2+ξ^2+τ^2) D) =
      K+256*t*D*(1-dot (gridSigns g.1 1) (gridSigns a 1)) := by
  simp [measurementSquare,measurementSite_normSq,measurementCopy,measurementDot_site,
    measurementCopyNorm,dot_smul_right,grid_dot_zero]
  ring

theorem measurementRow_square [NeZero D] {m : (Fin r → Bool) → ℕ} (g : GridGroup B q D)
    (v : PatternSite r m) (a : Fin D → Bool) (S : Finset (Fin B)) (i : Fin q)
    (w : Fin (r+1) → ℝ) (K t ξ τ : ℝ) :
    measurementSquare (gridSite (s:=s) t ξ τ g v) (measurementRow t a S i w)
        (measurementRowNorm K t (2+ξ^2+τ^2) D) =
      K+256*t*D*(1-dot (gridSigns g.1 1) (gridSigns a 1))+
        (2+1/16)*t-2*(if g.2.1= i then t else 0)-2*t*measurementColumn S g.2.2 -
          2*dot (gridSigns (signedPattern v.2.1 v.1) ξ) w := by
  simp only [measurementSquare,measurementSite_normSq,measurementRow,measurementDot_site,
    measurementCopyNorm,measurementRowNorm,dot_smul_right,spike]
  ring

theorem measurementBase_square [NeZero D] {m : (Fin r → Bool) → ℕ} (g : GridGroup B q D)
    (v : PatternSite r m) (j : Fin B) (t ξ τ : ℝ) :
    squaredDistance (gridSite (s:=s) t ξ τ g v) (measurementBase t j) =
      2+ξ^2+τ^2+(if g.2.2= j then 0 else 2*t^2) := by
  rw [squaredDistance_eq,measurementSite_normSq]
  simp only [measurementBase,measurementDot_site,normSq,grid_dot,spike_norm_sq,grid_dot_zero,
    Pi.zero_apply,spike]
  split <;> ring

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

/-- Squared-distance separation of two normalized copy vectors. -/
theorem measurementCopy_gap [NeZero D] {g a : Fin D → Bool} (h : g ≠ a) :
    2/(D:ℝ) ≤ 1-dot (gridSigns g 1) (gridSigns a 1) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have hone : (gridSigns g 1 j-gridSigns a 1 j)^2 = 4/(D:ℝ) := by
    cases hp : g j <;> cases hq : a j <;> simp_all only [gridSigns,cubeSign,
      Bool.false_eq_true,if_false,if_true,one_mul]
    all_goals first | exact False.elim (hj rfl) | rw [← sub_div,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)] <;> norm_num
  have hle : (gridSigns g 1 j-gridSigns a 1 j)^2 ≤ squaredDistance (gridSigns g 1) (gridSigns a 1) :=
    single_le_sum (fun k _ => sq_nonneg (gridSigns g 1 k-gridSigns a 1 k)) (mem_univ j)
  rw [hone,squaredDistance_eq] at hle
  simp only [normSq,gridSigns_norm_sq,one_pow] at hle
  rw [show 4/(D:ℝ)=2*(2/D) by ring] at hle
  linarith

/-- A single reserve direction works simultaneously for all measurement levels,
all selected rows, and all pattern directions for the fixed coreset. -/
theorem measurementReserve (m : (Fin r → Bool) → ℕ) (t ξ τ : ℝ)
    (Q : WeightedPointSet (Euclidean (Fintype.card (RealizedGridAxis B q D r s)))) (hs : Q.supportSize < s) :
    ∃ e, normSq e = 1 ∧ (∀ x ∈ gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ, dot x e=0) ∧
      (∀ x ∈ Q.support, dot x e=0) ∧
      ∀ c : MeasureSpace B q D r s, (∀ j, c (extraAxis (.inr j))=0) → dot (toCoordinates c) e=0 := by
  let v (y : Q.support) (i : Fin s) := fromCoordinates (V:=RealizedGridAxis B q D r s) y.1 (extraAxis (.inr i))
  obtain ⟨e,he,horth⟩ := exists_unit_orthogonal v (by simpa [WeightedPointSet.supportSize] using hs)
  have hall (c : MeasureSpace B q D r s) (hc : ∀ j, c (extraAxis (.inr j))=0) :
      dot (toCoordinates c) (toCoordinates (gridReserve e)) = 0 := by
    rw [dot_toCoordinates,dot_comm,gridReserve_dot]
    simp [dot,hc]
  refine ⟨toCoordinates (gridReserve e),?_,?_,?_,hall⟩
  · rw [normSq_toCoordinates]
    change dot (gridReserve e) (gridReserve e) = _
    rw [gridReserve_dot]
    exact he
  · intro x hx
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    exact hall _ (fun _ => add_zero 0)
  · intro y hy
    rw [dot_comm,dot_toCoordinates_left,gridReserve_dot]
    exact horth ⟨y,hy⟩

def prescribedCenter {d : ℕ} (e c : Euclidean d) (N : ℝ) :=
  c + Real.sqrt (N-normSq c) • e

theorem prescribedCenter_square {d : ℕ} (e c y : Euclidean d) (N : ℝ)
    (he : normSq e=1) (hc : dot c e=0) (hy : dot y e=0) (hN : normSq c ≤ N) :
    squaredDistance y (prescribedCenter e c N) = measurementSquare y c N := by
  rw [squaredDistance_eq,prescribedCenter,normSq_add,normSq_smul,dot_smul_right,
    dot_add_right,dot_smul_right,he,hc,hy,Real.sq_sqrt (sub_nonneg.mpr hN)]
  unfold measurementSquare
  ring

theorem measurementSquare_eq_dist {V : Type*} [Fintype V] (y c : V → ℝ) (N : ℝ) :
    measurementSquare y c N = squaredDistance y c + (N-normSq c) := by
  rw [squaredDistance_eq]; unfold measurementSquare; ring

/-- The arbitrary height cancels before perturbing a query. The resulting
estimate is uniform in K, including at the largest interpolation level. -/
theorem measurementSquare_perturb {d : ℕ} (y p c : Euclidean d) (N η R : ℝ)
    (hy : euclideanDistance y p ≤ η) (hp : euclideanDistance p c ≤ R) :
    |measurementSquare y c N-measurementSquare p c N| ≤ η*(2*R+η) := by
  have hdist := (abs_euclideanDistance_sub_le y p c).trans hy
  have htr := (euclideanDistance_triangle y p c).trans (add_le_add hy hp)
  have hsum : euclideanDistance y c + euclideanDistance p c ≤ 2*R+η := by linarith
  have hn := add_nonneg (euclideanDistance_nonneg y c) (euclideanDistance_nonneg p c)
  have hs (x : Euclidean d) : squaredDistance x c = euclideanDistance x c ^ 2 :=
    (Real.sq_sqrt (squaredDistance_nonneg x c)).symm
  rw [measurementSquare_eq_dist,measurementSquare_eq_dist,add_sub_add_right_eq_sub,hs,hs,
    sq_sub_sq,abs_mul,abs_of_nonneg hn]
  rw [mul_comm (euclideanDistance y c + euclideanDistance p c)]
  exact mul_le_mul hdist hsum hn ((abs_nonneg _).trans hdist)

theorem measurementSquare_row_pair (y : MeasureSpace B q D r s) (a : Fin D → Bool)
    (S : Finset (Fin B)) (i : Fin q) (θ : Fin (r+1) → ℝ) (t N : ℝ) (ht : 0 ≤ t) :
    min (measurementSquare y (measurementRow t a S i (t • θ)) N)
        (measurementSquare y (measurementRow t a S i ((-t) • θ)) N) =
      measurementSquare y (measurementRow t a S i 0) N-2*t*|dot y (measurementPattern θ)| := by
  have he (v : ℝ) : measurementRow (s:=s) t a S i (v • θ) =
      measurementRow t a S i 0 + v • measurementPattern θ := by
    funext j
    rcases j with b|row|c|j|v <;> simp [measurementRow,measurementPattern,gridBlocks]
  rw [he,he]
  simp only [measurementSquare,dot_add_right,dot_smul_right]
  cases le_total 0 (dot y (measurementPattern θ)) with
  | inl h =>
    rw [abs_of_nonneg h,min_eq_left (by nlinarith [mul_nonneg ht h])]
    ring
  | inr h =>
    rw [abs_of_nonpos h,min_eq_right (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht h])]
    ring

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

theorem measurement_sq_to_zero {d : ℕ} (x : Euclidean d) :
    euclideanDistance x 0 ^ 2 = normSq x := by
  rw [euclideanDistance,Real.sq_sqrt (squaredDistance_nonneg _ _),squaredDistance_eq_normSq_sub,sub_zero]

theorem measurementGrid_perturb [NeZero D] {m : (Fin r → Bool) → ℕ} (g : GridGroup B q D)
    (v : PatternSite r m) (y c : MeasureSpace B q D r s) (t ξ τ η N : ℝ)
    (ht : 2 ≤ t) (hξ : ξ^2 ≤ 1) (hτ : τ^2 ≤ 1) (hη : η ≤ 1)
    (hsmall : η*(D:ℝ) ≤ 1/1000000) (hc : normSq c ≤ (130*t*D)^2)
    (hy : euclideanDistance (toCoordinates y) (toCoordinates (gridSite t ξ τ g v)) ≤ η) :
    |measurementSquare y c N-measurementSquare (gridSite t ξ τ g v) c N| ≤ t/1024 := by
  let p := gridSite (s:=s) t ξ τ g v
  have hD : (1:ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have htd : t ≤ t*(D:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ t)]
  have hp : euclideanDistance (toCoordinates p) 0 ≤ 2*(t*D) := by
    apply le_of_sq_le_sq _ (by positivity : 0 ≤ 2*(t*D))
    rw [measurement_sq_to_zero,normSq_toCoordinates,measurementSite_normSq]
    have hsq := pow_le_pow_left₀ (by linarith : 0≤ t) htd 2
    nlinarith [sq_nonneg (t-2)]
  have hc' : euclideanDistance 0 (toCoordinates c) ≤ 130*t*D := by
    rw [euclideanDistance_comm]
    apply le_of_sq_le_sq _ (by positivity)
    rwa [measurement_sq_to_zero,normSq_toCoordinates]
  have hpc := (euclideanDistance_triangle (toCoordinates p) 0 (toCoordinates c)).trans (add_le_add hp hc')
  have h := measurementSquare_perturb (toCoordinates y) (toCoordinates p) (toCoordinates c) N η _ hy hpc
  simp only [measurementSquare,normSq_toCoordinates,dot_toCoordinates] at h ⊢
  apply h.trans
  have hη₀ := (euclideanDistance_nonneg _ _).trans hy
  have hpoly : η*(2*(2*(t*D)+130*t*D)+η) ≤ 265*t*(η*D) := by
    have h := mul_le_mul_of_nonneg_left (show η ≤ t*(D:ℝ) by linarith) hη₀
    nlinarith only [h]
  exact hpoly.trans (by nlinarith only [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 265*t by linarith),ht])

theorem measurementGrid_projection {m : (Fin r → Bool) → ℕ} (g : GridGroup B q D)
    (v : PatternSite r m) (y : MeasureSpace B q D r s) (θ : Fin (r+1) → ℝ)
    (t ξ τ η : ℝ) (hξ : 0 ≤ ξ) (hθ : normSq θ=1)
    (hy : euclideanDistance (toCoordinates y) (toCoordinates (gridSite t ξ τ g v)) ≤ η) :
    |dot y (measurementPattern θ)| ≤ ξ+η := by
  let p := gridSite (s:=s) t ξ τ g v
  have hp : |dot p (measurementPattern θ)| ≤ ξ := by
    rw [measurementPattern,measurementDot_site]
    simp only [Pi.zero_apply,mul_zero,add_zero,zero_add,grid_dot_zero]
    simpa only [mul_one] using measurement_dot_bound (gridSigns (signedPattern v.2.1 v.1) ξ) θ
      hξ (by norm_num : (0:ℝ) ≤ 1) (le_of_eq (gridSigns_norm_sq _ _)) (by simpa [hθ])
  have hn : normSq (measurementPattern (B:=B) (q:=q) (D:=D) (s:=s) θ) ≤ 1^2 := by
    simp [measurementPattern,normSq,grid_dot,grid_dot_zero] at hθ ⊢
    exact hθ.le
  have hη := (euclideanDistance_nonneg _ _).trans hy
  have he := pow_le_pow_left₀ (euclideanDistance_nonneg _ _) hy 2
  rw [euclideanDistance,squaredDistance_toCoordinates,Real.sq_sqrt (squaredDistance_nonneg _ _),
    squaredDistance_eq_normSq_sub] at he
  have hd := measurement_dot_bound (y-p) (measurementPattern θ) hη (by norm_num : (0:ℝ) ≤ 1) he hn
  have heq : dot (y-p) (measurementPattern θ) = dot y (measurementPattern θ)-dot p (measurementPattern θ) := by
    rw [dot_comm,dot_sub_right,dot_comm _ y,dot_comm _ p]
  rw [heq,mul_one] at hd
  have h := abs_add_le (dot y (measurementPattern θ)-dot p (measurementPattern θ)) (dot p (measurementPattern θ))
  rw [sub_add_cancel] at h
  linarith

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

def measurementOffsetCopy (y : MeasureSpace B q D r s) (a : Fin D → Bool) (t r₂ : ℝ) :=
  measurementSquare y (measurementCopy t a) (measurementCopyNorm 0 t r₂ D)
def measurementOffsetRow (y : MeasureSpace B q D r s) (a : Fin D → Bool) (S : Finset (Fin B))
    (i : Fin q) (t r₂ : ℝ) :=
  measurementSquare y (measurementRow t a S i 0) (measurementRowNorm 0 t r₂ D)
def measurementReduction (y : MeasureSpace B q D r s) (θ : Fin (r+1) → ℝ) (t : ℝ) :=
  2*t*|dot y (measurementPattern θ)|
def copyGap (g a : Fin D → Bool) (t : ℝ) :=
  256*t*D*(1-dot (gridSigns g 1) (gridSigns a 1))
def rowOffset (gap t : ℝ) (col : Fin B) (row i : Fin q) (S : Finset (Fin B)) :=
  gap+(2+1/16)*t-2*(if row= i then t else 0)-2*t*measurementColumn S col

theorem copyGap_self [NeZero D] (a : Fin D → Bool) (t : ℝ) : copyGap a a t=0 := by
  simp [copyGap,gridSigns_norm_sq]
theorem copyGap_other [NeZero D] {g a : Fin D → Bool} (h : g≠a) (t : ℝ) (ht : 0 ≤ t) :
    512*t ≤ copyGap g a t := by
  have h₀ := mul_le_mul_of_nonneg_left (measurementCopy_gap h) (show 0 ≤ 256*t*D by positivity)
  have hD : (D:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  change _ ≤ 256*t*D*(1-dot _ _)
  calc
    512*t = 256*t*D*(2/(D:ℝ)) := by field_simp [hD]; ring
    _ ≤ _ := h₀

theorem measurementNear_chart [NeZero D] {m : (Fin r → Bool) → ℕ} (g : GridGroup B q D) (v : PatternSite r m)
    (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ)
    (y : MeasureSpace B q D r s) (t ξ τ η : ℝ) (ht : 2 ≤ t) (hB : (B:ℝ) ≤ t^2)
    (hξ₀ : 0 ≤ ξ) (hξ : ξ^2 ≤ 1) (hτ : τ^2 ≤ 1) (hη : η ≤ 1)
    (hsmall : η*(D:ℝ) ≤ 1/1000000) (hxη : ξ+η ≤ 1/64) (hθ : ∀ i, normSq (θ i)=1)
    (hy : euclideanDistance (toCoordinates y) (toCoordinates (gridSite t ξ τ g v)) ≤ η) :
    let r₂ := 2+ξ^2+τ^2
    let gap := copyGap g.1 a t
    |measurementOffsetCopy y a t r₂-gap| ≤ t/1024 ∧
    ∀ i, |measurementOffsetRow y a (S i) i t r₂-rowOffset gap t g.2.2 g.2.1 i (S i)| ≤ t/1024 ∧
      0 ≤ measurementReduction y (θ i) t ∧ measurementReduction y (θ i) t ≤ t/32 := by
  let r₂ := 2+ξ^2+τ^2
  have ht₀ : 0 ≤ t := by linarith
  have hD : (1:ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hs : t^2 ≤ (t*D)^2 := pow_le_pow_left₀ ht₀
    (by nlinarith only [mul_le_mul_of_nonneg_left hD ht₀]) 2
  constructor
  · have hb : normSq (measurementCopy (B:=B) (q:=q) (r:=r) (s:=s) t a) ≤ (130*t*D)^2 := by
      rw [measurementCopy_normSq]
      nlinarith only [sq_nonneg (t*D)]
    have h := measurementGrid_perturb g v y _ t ξ τ η (measurementCopyNorm 0 t r₂ D)
      ht hξ hτ hη hsmall hb hy
    dsimp only [r₂] at h
    rw [measurementCopy_square,zero_add] at h
    exact h
  · intro i
    have hb : normSq (measurementRow (r:=r) (s:=s) t a (S i) i 0) ≤ (130*t*D)^2 := by
      rw [measurementRow_normSq]
      have hz : normSq (0 : Fin (r+1) → ℝ)=0 := by simp [normSq,dot]
      rw [hz]
      nlinarith only [hB,hs,sq_nonneg (t*D)]
    have h := measurementGrid_perturb g v y _ t ξ τ η (measurementRowNorm 0 t r₂ D)
      ht hξ hτ hη hsmall hb hy
    dsimp only [r₂] at h
    rw [measurementRow_square,zero_add,grid_dot_zero,mul_zero,sub_zero] at h
    have hp := (measurementGrid_projection g v y (θ i) t ξ τ η hξ₀ (hθ i) hy).trans hxη
    refine ⟨h,mul_nonneg (by linarith) (abs_nonneg _),?_⟩
    unfold measurementReduction
    nlinarith only [mul_le_mul_of_nonneg_left hp ht₀]

theorem measurementNear_baseline [NeZero B] [NeZero D] {m : (Fin r → Bool) → ℕ}
    (g : GridGroup B q D) (v : PatternSite r m) (y : MeasureSpace B q D r s) (t ξ τ η : ℝ)
    (hy : euclideanDistance (toCoordinates y) (toCoordinates (gridSite t ξ τ g v)) ≤ η) :
    |nearestDistance (fun j => toCoordinates (measurementBase (B:=B) (q:=q) (D:=D) (r:=r) (s:=s) t j))
        (toCoordinates y)-Real.sqrt (2+ξ^2+τ^2)| ≤ η := by
  let p := toCoordinates (gridSite (s:=s) t ξ τ g v)
  let c j := toCoordinates (measurementBase (q:=q) (D:=D) (r:=r) (s:=s) t (j:Fin B))
  have hd j : euclideanDistance p (c j) = Real.sqrt (2+ξ^2+τ^2+(if g.2.2= j then 0 else 2*t^2)) := by
    rw [euclideanDistance,show squaredDistance p (c j)=_ from squaredDistance_toCoordinates _ _,measurementBase_square]
  have hn : nearestDistance c p = Real.sqrt (2+ξ^2+τ^2) := by
    apply le_antisymm
    · apply (nearestDistance_le _ _ g.2.2).trans
      rw [hd,if_pos rfl,add_zero]
    · apply le_finiteMin
      intro j
      rw [hd]
      apply Real.sqrt_le_sqrt
      split <;> nlinarith [sq_nonneg t]
  have h := (abs_nearestDistance_sub_le c (toCoordinates y) p).trans hy
  rwa [hn] at h

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q : ℕ}
structure MeasuringOffsets (I : Type*) where
  ref : ℝ
  row : I → ℝ
  reduction : I → ℝ

/-- The row/column discrimination furnished by (30), including the perturbation
to an arbitrary representative in the group's neighborhood. -/
theorem measurement_discrimination (t gap : ℝ) (ht : 0 < t) (j : Fin B) (i : Fin q)
    (S : Fin q → Finset (Fin B)) (v : MeasuringOffsets (Fin q))
    (href : |v.ref-gap| ≤ t/1024)
    (hw : ∀ h, |v.row h-rowOffset gap t j i h (S h)| ≤ t/1024 ∧
      0 ≤ v.reduction h ∧ v.reduction h ≤ t/32) :
    (gap=0 → -t ≤ v.ref ∧ v.ref ≤ t ∧
      (j ∈ S i → -t ≤ v.row i-v.reduction i ∧ v.row i ≤ v.ref ∧
        (∀ h, v.row i ≤ v.row h) ∧ (∀ h, v.row i-v.reduction i ≤ v.row h-v.reduction h)) ∧
      (j ∉ S i → ∀ h, v.ref ≤ v.row h-v.reduction h)) ∧
      (512*t ≤ gap → 500*t ≤ v.ref ∧ ∀ h, 500*t ≤ v.row h-v.reduction h) := by
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp href
  have bounds (h : Fin q) := abs_le.mp (hw h).1
  have hother (h : Fin q) (hne : i≠h) : gap+t ≤ v.row h-v.reduction h := by
    have hb := (bounds h).1
    dsimp [rowOffset,measurementColumn] at hb
    rw [if_neg hne] at hb
    split at hb <;> nlinarith only [hb,(hw h).2.2,ht]
  have hsame (hs : j ∈ S i) : gap-t/16-t/1024 ≤ v.row i ∧ v.row i ≤ gap-t/16+t/1024 := by
    have hb := bounds i
    simp only [rowOffset,measurementColumn,if_pos rfl,if_pos hs,if_true] at hb
    constructor <;> linarith [hb.1,hb.2]
  have hnot (hs : j ∉ S i) : gap+3*t/16-t/1024 ≤ v.row i := by
    have hb := (bounds i).1
    simp only [rowOffset,measurementColumn,if_pos rfl,if_neg hs,if_true] at hb
    linarith
  constructor
  · rintro rfl
    refine ⟨by linarith,by linarith,?_,?_⟩
    · intro hs
      obtain ⟨hl,hu⟩ := hsame hs
      refine ⟨by linarith [(hw i).2.2],by linarith,?_,?_⟩
      · intro h
        rcases eq_or_ne i h with rfl|hne
        · rfl
        · linarith [hother h hne,(hw h).2.1]
      · intro h
        rcases eq_or_ne i h with rfl|hne
        · rfl
        · linarith [hother h hne,(hw i).2.1]
    · intro hs h
      rcases eq_or_ne i h with rfl|hne
      · linarith [hnot hs,(hw i).2.2]
      · linarith [hother h hne]
  · intro hgap
    refine ⟨by linarith,?_⟩
    intro h
    rcases eq_or_ne i h with rfl|hne
    · by_cases hs : j ∈ S i
      · linarith [(hsame hs).1,(hw i).2.2]
      · linarith [hnot hs,(hw i).2.2]
    · linarith [hother h hne]

end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Real Set

/-- At all sufficiently close relative levels the power increments differ
from the derivative at the central level by a factor of at most two. -/
theorem measurementPowerWindow (α : ℝ) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ K a b : ℝ, 0 < K → a ≤ b →
      (1-δ)*K ≤ a → b ≤ (1+δ)*K →
      (α*K^(α-1)/2)*(b-a) ≤ b^α-a^α ∧
        b^α-a^α ≤ (2*α*K^(α-1))*(b-a) := by
  have hc : ContinuousAt (fun x : ℝ => x^(α-1)) 1 :=
    Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  obtain ⟨ρ,hρ,hclose⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
  let δ := min (ρ/2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ ≤ 1/2 := min_le_right _ _
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro K a b hK hab ha hb
  have ha₀ : 0 < a := lt_of_lt_of_le (mul_pos (by linarith) hK) ha
  rcases hab.eq_or_lt with he|hl
  · simp [he]
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x^α)
    (fun x => α*x^(α-1)) hl (Real.continuous_rpow_const hα.le).continuousOn
    (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (ha₀.trans hx.1))))
  have hlo := (le_div_iff₀ hK).2 (ha.trans hc.1.le)
  have hhi := (div_le_iff₀ hK).2 (hc.2.le.trans hb)
  have hrel : |c/K-1| < ρ := by
    have hh := min_le_left (ρ/2) (1/2:ℝ)
    change δ ≤ ρ/2 at hh
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hc' := hclose (show dist (c/K) 1 < ρ by simpa [Real.dist_eq] using hrel)
  simp only [Real.dist_eq,Real.one_rpow] at hc'
  have hlo' := (abs_lt.mp hc').1
  have hhi' := (abs_lt.mp hc').2
  have hcp : 0 < c := ha₀.trans hc.1
  have hpow : c^(α-1) = (c/K)^(α-1)*K^(α-1) := by
    rw [← Real.mul_rpow (div_nonneg hcp.le hK.le) hK.le,div_mul_cancel₀ _ hK.ne']
  have hfactor := mul_pos hα (Real.rpow_pos_of_pos hK (α-1))
  have hs := (eq_div_iff (sub_ne_zero.mpr hl.ne')).mp he
  rw [hpow] at hs
  change α*((c/K)^(α-1)*K^(α-1))*(b-a) = b^α-a^α at hs
  rw [← hs]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hl.le)
    nlinarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ (c/K)^(α-1) by linarith) hfactor.le]
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hl.le)
    nlinarith only [mul_le_mul_of_nonneg_left (show (c/K)^(α-1) ≤ 2 by linarith) hfactor.le]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real
def measurementCap (α K t : ℝ) := ((K+128*t)^α-K^α)/2
def measurementPrice (α r₂ K t : ℝ) := r₂^α-(K+128*t)^α
def measurementSlope (α K : ℝ) := α*K^(α-1)

/-- The pointwise comparisons used for the two clipped tests. Every inequality
comes from the same power window, uniformly in the interpolation level. -/
theorem measurementClipMargins {α δ K t : ℝ}
    (hα : 0 < α) (hK : 0 < K) (ht : 0 < t)
    (hwide : 512*t ≤ δ*K)
    (hwindow : ∀ a b : ℝ, a ≤ b → (1-δ)*K ≤ a → b ≤ (1+δ)*K →
      (α*K^(α-1)/2)*(b-a) ≤ b^α-a^α ∧ b^α-a^α ≤ (2*α*K^(α-1))*(b-a)) :
    let s := measurementSlope α K
    let L := measurementCap α K t
    32*t*s ≤ L ∧ L ≤ 128*t*s ∧
    (K+t)^α-(K-t)^α ≤ L ∧
    (K+128*t)^α-(K+t)^α ≥ 2*t*s ∧
    (K+500*t)^α-(K+128*t)^α ≥ L+2*t*s := by
  dsimp only [measurementSlope,measurementCap]
  have hs := mul_pos hα (Real.rpow_pos_of_pos hK (α-1))
  have hw (x y : ℝ) (hx : -t ≤ x) (hy : y ≤ 500*t) (hxy : x ≤ y) :=
    hwindow (K+x) (K+y) (by linarith) (by nlinarith only [hwide,hx,ht]) (by nlinarith only [hwide,hy,ht])
  have ha := hwindow K (K+128*t) (by linarith) (by nlinarith only [hwide,ht]) (by nlinarith only [hwide,ht])
  have hb := hw (-t) t (by rfl) (by linarith) (by linarith)
  have hc := hw t (128*t) (by linarith) (by linarith) (by linarith)
  have hd := hw (128*t) (500*t) (by linarith) (by rfl) (by linarith)
  simp only [← sub_eq_add_neg] at hb
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨_,hb⟩ := hb
  obtain ⟨hc,_⟩ := hc
  obtain ⟨hd,_⟩ := hd
  have hst := mul_pos ht hs
  constructor
  · nlinarith only [ha₁]
  constructor
  · nlinarith only [ha₂]
  constructor
  · nlinarith only [hb,ha₁,hst]
  constructor
  · nlinarith only [hc,hst]
  · nlinarith only [hd,ha₂,hst]

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real

def measuringReference (b s β l : ℝ) := min b (s+β-l)
def measuringRows {I : Type*} [Fintype I] (b s β l : ℝ) (w : I → ℝ) :=
  min (measuringReference b s β l) (finiteMin (fun i => w i+β))
def measuringU (b s β L : ℝ) := measuringReference b s β 0-measuringReference b s β L
def measuringDelta {I : Type*} [Fintype I] (b s β L : ℝ) (w₀ w₁ : I → ℝ) :=
  cappedDifference (measuringRows b s β 0 w₀) (measuringRows b s β 0 w₁) (measuringReference b s β L)

theorem measuringReference_le {b s β l l' : ℝ} (h : l ≤ l') :
    measuringReference b s β l' ≤ measuringReference b s β l :=
  min_le_min_left _ (by linarith)

theorem measuringU_bounds (b s β L : ℝ) (hL : 0 ≤ L) :
    0 ≤ measuringU b s β L ∧ measuringU b s β L ≤ L := by
  have hr := measuringReference_le (b:=b) (s:=s) (β:=β) hL
  refine ⟨sub_nonneg.mpr hr,?_⟩
  unfold measuringU measuringReference
  rcases le_total b (s+β-L) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith)]
    linarith
  · rw [min_eq_right h]
    linarith [min_le_right b (s+β-0)]

theorem measuringDelta_bounds {I : Type*} [Fintype I] [Nonempty I]
    (b s β L : ℝ) (w₀ w₁ : I → ℝ) (hL : 0 ≤ L) (hw : ∀ i, w₁ i ≤ w₀ i) :
    0 ≤ measuringDelta b s β L w₀ w₁ ∧ measuringDelta b s β L w₀ w₁ ≤ measuringU b s β L := by
  have hrows : measuringRows b s β 0 w₁ ≤ measuringRows b s β 0 w₀ :=
    min_le_min_left _ (finiteMin_mono (fun i => add_le_add (hw i) le_rfl))
  unfold measuringDelta measuringU
  have h₀ := min_le_left (measuringReference b s β 0) (finiteMin (fun i => w₀ i+β))
  have h₁ := measuringReference_le (b:=b) (s:=s) (β:=β) hL
  unfold cappedDifference
  exact ⟨sub_nonneg.mpr (max_le_max_right _ hrows),by
    have h : max (measuringRows b s β 0 w₀) (measuringReference b s β L) ≤ measuringReference b s β 0 :=
      max_le h₀ h₁
    linarith [le_max_right (measuringRows b s β 0 w₁) (measuringReference b s β L)]⟩

theorem measuringDelta_four {I : Type*} [Fintype I]
    (b s β L : ℝ) (w₀ w₁ : I → ℝ) (hL : 0 ≤ L) :
    measuringDelta b s β L w₀ w₁ = measuringRows b s β 0 w₀-measuringRows b s β 0 w₁-
      measuringRows b s β L w₀+measuringRows b s β L w₁ := by
  have he (w : I → ℝ) :
      min (measuringRows b s β 0 w) (measuringReference b s β L) = measuringRows b s β L w := by
    unfold measuringRows
    rw [min_right_comm,min_eq_right (measuringReference_le hL)]
  rw [measuringDelta,cappedDifference_four_terms,he,he]

/-- In a different copy both clipped queries coincide with the baseline.
The inequality applies to every direction and every selected set. -/
theorem measuring_off_copy {I : Type*} [Fintype I] [Nonempty I]
    (b s β L : ℝ) (w₀ w₁ : I → ℝ) (hL : 0 ≤ L) (hr : b ≤ s+β-L)
    (h₀ : ∀ i, b ≤ w₀ i+β) (h₁ : ∀ i, b ≤ w₁ i+β) :
    measuringU b s β L=0 ∧ measuringDelta b s β L w₀ w₁=0 := by
  have he (w : I → ℝ) (hw : ∀ i, b ≤ w i+β) :
      measuringRows b s β 0 w= b := by
    unfold measuringRows measuringReference
    rw [min_eq_left (by linarith : b ≤ s+β-0), min_eq_left (le_finiteMin _ _ hw)]
  simp only [measuringU,measuringDelta,he w₀ h₀,he w₁ h₁,measuringReference,
    min_eq_left hr,min_eq_left (by linarith : b ≤ s+β-0),cappedDifference,sub_self,and_self]

theorem measuring_active_reference (b s β L : ℝ) (hL : 0 ≤ L) (hr : s+β ≤ b) :
    measuringU b s β L= L := by
  unfold measuringU measuringReference
  rw [min_eq_right (by linarith),min_eq_right (by linarith)]
  ring

theorem measuring_unselected {I : Type*} [Fintype I] [Nonempty I]
    (b s β L : ℝ) (w₀ w₁ : I → ℝ)
    (h₀ : ∀ i, s ≤ w₀ i) (h₁ : ∀ i, s ≤ w₁ i) :
    measuringDelta b s β L w₀ w₁=0 := by
  have he (w : I → ℝ) (h : ∀ i, s ≤ w i) :
      measuringRows b s β 0 w= measuringReference b s β 0 := by
    apply min_eq_left
    apply le_finiteMin
    intro i
    exact (min_le_right _ _).trans (by linarith [h i] : s+β-0 ≤ w i+β)
  simp [measuringDelta,he _ h₀,he _ h₁,cappedDifference]

theorem measuring_selected {I : Type*} [Fintype I]
    (b s β L : ℝ) (w₀ w₁ : I → ℝ) (i : I)
    (hr : s+β ≤ b) (hL : 0 ≤ L) (h₁ : w₁ i ≤ w₀ i) (h₀ : w₀ i ≤ s) (hcap : s-w₁ i ≤ L)
    (hmin₀ : ∀ j, w₀ i ≤ w₀ j) (hmin₁ : ∀ j, w₁ i ≤ w₁ j) :
    measuringDelta b s β L w₀ w₁ = w₀ i-w₁ i := by
  letI : Nonempty I := ⟨i⟩
  have he (w : I → ℝ) (hw : w i ≤ s) (hm : ∀ j, w i ≤ w j) :
      measuringRows b s β 0 w= w i+β := by
    have hmin : finiteMin (fun j => w j+β) = w i+β := le_antisymm (finiteMin_le _ i)
      (le_finiteMin _ _ fun j => add_le_add (hm j) le_rfl)
    unfold measuringRows measuringReference
    rw [hmin,min_eq_right (by linarith : s+β-0 ≤ b),min_eq_right (by linarith : w i+β ≤ s+β-0)]
  simp only [measuringDelta,he _ h₀ hmin₀,he _ (h₁.trans h₀) hmin₁,measuringReference,
    min_eq_right (by linarith : s+β-L ≤ b),cappedDifference,
    max_eq_left (by linarith : s+β-L ≤ w₀ i+β),max_eq_left (by linarith : s+β-L ≤ w₁ i+β)]
  ring
end CapacitatedCoresets
namespace CapacitatedCoresets
open Real
/-- Consequences of the power-increment bounds for prices at a near point. -/
theorem measurementPrice_margins {α K t r₂ b : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hK : t ≤ K)
    (hb : |b-r₂^α| ≤ t*measurementSlope α K)
    (hcap : 0 ≤ measurementCap α K t)
    (hactive : 2*t*measurementSlope α K ≤ (K+128*t)^α-(K+t)^α)
    (hoff : measurementCap α K t+2*t*measurementSlope α K ≤ (K+500*t)^α-(K+128*t)^α) :
    (∀ v : ℝ, -t ≤ v → v ≤ t → (K+v)^α+measurementPrice α r₂ K t ≤ b) ∧
    ∀ v : ℝ, 500*t ≤ v → b ≤ (K+v)^α+measurementPrice α r₂ K t-measurementCap α K t := by
  have hK₀ := ht.trans_le hK
  have hs : 0 < measurementSlope α K := mul_pos hα (Real.rpow_pos_of_pos hK₀ _)
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  constructor
  · intro v hv hv'
    have h := Real.rpow_le_rpow (by linarith : 0 ≤ K+v) (by linarith : K+v ≤ K+t) hα.le
    unfold measurementPrice
    linarith [mul_pos ht hs]
  · intro v hv
    have h := Real.rpow_le_rpow (by linarith : 0 ≤ K+500*t) (by linarith : K+500*t ≤ K+v) hα.le
    unfold measurementPrice
    linarith [mul_pos ht hs]

/-- Scaling the unpriced costs by 1-epsilon, as in Lemma 10.5, preserves
the inactive-copy decision even for the query lowering the copy price. -/
theorem measurement_discount_inactive {α K t ε r₂ v l : ℝ} (hα : 0 < α)
    (ht : 0 < t) (hK : 0 < K) (he : 0 ≤ ε) (he₁ : ε < 1) (hr₂ : 0 ≤ r₂)
    (hv : 500*t ≤ v) (hl : l ≤ measurementCap α K t)
    (herr : ε*(K+500*t)^α ≤ t*measurementSlope α K)
    (hgap : measurementCap α K t+2*t*measurementSlope α K ≤ (K+500*t)^α-(K+128*t)^α) :
    (1-ε)*r₂^α < (1-ε)*(K+v)^α+measurementPrice α r₂ K t-l := by
  have hw := Real.rpow_le_rpow (by linarith : 0 ≤ K+500*t) (by linarith : K+500*t ≤ K+v) hα.le
  have hs : 0 < t*measurementSlope α K := mul_pos ht (mul_pos hα (Real.rpow_pos_of_pos hK _))
  unfold measurementPrice
  nlinarith only [hgap,herr,hl,hs,mul_nonneg he (Real.rpow_nonneg hr₂ α),
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr he₁.le)]

theorem measurement_discount_precision {α K t ε : ℝ} (hα : 0 < α) (hK : 0 < K) (he : 0 ≤ ε)
    (ht : 0 < t) (h₀ : 500*t ≤ K) (hsmall : ε*K*(2:ℝ)^α ≤ α*t) :
    ε*(K+500*t)^α ≤ t*measurementSlope α K := by
  have h := Real.rpow_le_rpow (by linarith : 0 ≤ K+500*t) (by linarith : K+500*t ≤ 2*K) hα.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hK.le] at h
  have hpow : K^α = K*K^(α-1) := by
    rw [Real.rpow_sub_one hK.ne']
    field_simp
  have hmul := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hK.le (α-1))
  unfold measurementSlope
  rw [hpow] at h
  nlinarith only [hmul,mul_le_mul_of_nonneg_left h he]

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
    finiteMin (fun i => f (e i))= finiteMin f := by
  apply le_antisymm
  · apply le_finiteMin
    intro j
    simpa using finiteMin_le (fun i => f (e i)) (e.symm j)
  · apply le_finiteMin
    intro i
    exact finiteMin_le _ _

theorem finiteMin_congr' {f g : I → ℝ} (h : ∀ i, f i = g i) : finiteMin f= finiteMin g :=
  congrArg finiteMin (funext h)

theorem measured_family_comparison {d k : ℕ} [Nonempty J]
    {P Q : WeightedPointSet (Euclidean d)} {ε z : ℝ} (he : 0 < ε) (he₁ : ε < 1)
    (hc : IsCapacitatedCoreset P Q k z ε) (hk : Fintype.card J ≤ k)
    (C : J → Euclidean d) (β : J → ℝ) (w : Euclidean d → J → ℝ) (budget : Euclidean d → ℝ)
    (hreal : ∀ y, y ∈ P.support ∨ y ∈ Q.support → ∀ j, euclideanDistance y (C j)^z = w y j)
    (hbudget : ∀ y ∈ P.support, ∀ j,
      (1-ε)*w y j+β j = finiteMin (fun i => (1-ε)*w y i+β i) → w y j ≤ budget y) :
    |Q.sum (fun y => finiteMin (fun j => w y j+β j))-P.sum (fun y => finiteMin (fun j => w y j+β j))|
      ≤ ε*P.sum budget := by
  classical
  let e := (Fintype.equivFin J).symm
  let n := Fintype.card J
  letI : NeZero n := ⟨Fintype.card_ne_zero⟩
  let c (j : Fin n) := C (e j)
  let p (j : Fin n) := β (e j)
  let cost := euclideanCost z c
  let choose (y : Euclidean d) := Classical.choose (finiteMin_attained (fun i => (1-ε)*cost y i+p i))
  have hchoice (y : Euclidean d) := Classical.choose_spec (finiteMin_attained (fun i => (1-ε)*cost y i+p i))
  have hmin (y : Euclidean d) (hy : y ∈ P.support ∨ y ∈ Q.support) (γ : ℝ) :
      finiteMin (fun i => γ*cost y i+p i) = finiteMin (fun j => γ*w y j+β j) := by
    calc
      _ = finiteMin (fun i : Fin n => γ*w y (e i)+β (e i)) :=
        finiteMin_congr' fun i => by rw [show cost y i= w y (e i) from hreal y hy _]
      _ = _ := finiteMin_equivalence e (fun j => γ*w y j+β j)
  have h := lemma10_5_priced_comparison he he₁ hc Fintype.card_pos hk c p choose (fun y _ => hchoice y)
  have hsum (T : WeightedPointSet (Euclidean d)) (hT : ∀ y ∈ T.support, y ∈ P.support ∨ y ∈ Q.support) :
      pricedCost T cost p 1 = T.sum (fun y => finiteMin (fun j => w y j+β j)) := by
    apply weighted_sum_congr T
    intro y hy
    simpa only [one_mul] using hmin y (hT y hy) 1
  change |pricedCost Q cost p 1-pricedCost P cost p 1| ≤ _ at h
  rw [hsum Q (fun _ hy => Or.inr hy),hsum P (fun _ hy => Or.inl hy)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ he.le
  apply P.sum_mono
  intro y hy
  have hj := hchoice y
  change (1-ε)*cost y (choose y)+p (choose y) = _ at hj
  have hh : cost y (choose y)= w y (e (choose y)) := hreal y (Or.inl hy) _
  rw [hh,hmin y (Or.inl hy)] at hj
  change cost y (choose y) ≤ _
  exact hh.le.trans (hbudget y hy _ hj)

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}
abbrev MeasuringIndex (B q : ℕ) := Fin B ⊕ (Unit ⊕ Fin q × Bool)

/-- With mode none all row slots repeat the reference center. For some false
they repeat the zero-direction row center; some true uses its opposite pair. -/
def measuringDirection (mode side : Bool) (t : ℝ) (θ : Fin (r+1) → ℝ) :=
  if mode then (if side then t else -t) • θ else 0

def measuringProjected (mode : Option Bool) (t : ℝ) (a : Fin D → Bool)
    (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) :
    MeasuringIndex B q → MeasureSpace B q D r s
  | .inl j => measurementBase t j
  | .inr (.inl _) => measurementCopy t a
  | .inr (.inr (i,b)) => match mode with
    | none => measurementCopy t a
    | some h => measurementRow t a (S i) i (measuringDirection h b t (θ i))

def measuringNorm (mode : Option Bool) (K t r₂ : ℝ) (D : ℕ) : MeasuringIndex B q → ℝ
  | .inl _ => t^2
  | .inr (.inl _) => measurementCopyNorm K t r₂ D
  | .inr (.inr _) => if mode.isSome then measurementRowNorm K t r₂ D else measurementCopyNorm K t r₂ D

def measuringIndexPrice (mode : Option Bool) (β l : ℝ) : MeasuringIndex B q → ℝ
  | .inl _ => 0
  | .inr (.inl _) => β-l
  | .inr (.inr _) => if mode.isSome then β else β-l

def measuringSquare (mode : Option Bool) (y : MeasureSpace B q D r s) (K t r₂ : ℝ) (a : Fin D → Bool)
    (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) (j : MeasuringIndex B q) :=
  measurementSquare y (measuringProjected mode t a S θ j) (measuringNorm mode K t r₂ D j)

theorem measuringIndex_limit {k : ℕ} (hk : B+2*q+1 ≤ k) : Fintype.card (MeasuringIndex B q) ≤ k := by
  simpa [MeasuringIndex,Fintype.card_prod,mul_comm,add_assoc,add_comm,add_left_comm] using hk

theorem measuringIndex_height [NeZero D] [NeZero q] [NeZero B]
    (mode : Option Bool) (K t r₂ : ℝ) (a : Fin D → Bool)
    (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) (hθ : ∀ i, normSq (θ i)=1)
    (ht : 2 ≤ t) (hB : (B:ℝ) ≤ t^2) (hr : r₂ ≤ 4) (hK : 20000*t^2*(D:ℝ)^2 ≤ K)
    (j : MeasuringIndex B q) :
    normSq (measuringProjected (s:=s) mode t a S θ j) ≤ measuringNorm mode K t r₂ D j := by
  have hz : normSq (0 : Fin (r+1) → ℝ)=0 := by simp [normSq,dot]
  have h i (w : Fin (r+1) → ℝ) := measurementHeight_bounds (s:=s) t K r₂ ht hB hr hK a (S i) i w
  have hc := (h 0 0 (by rw [hz]; exact sq_nonneg t)).1
  rcases j with j|u|⟨i,b⟩
  · simp [measuringProjected,measuringNorm,measurementBase,normSq,grid_dot,spike_norm_sq,grid_dot_zero]
  · exact hc
  · cases mode with
    | none => exact hc
    | some b' =>
      apply (h i _ _).2
      cases b' <;> cases b <;> simp only [measuringDirection,if_true,if_false,Bool.false_eq_true,
        normSq_smul,hθ,neg_sq,mul_one,hz,sq_nonneg,le_refl,ite_true,ite_false]

theorem measuringIndex_orthogonal (mode : Option Bool) (t : ℝ) (a : Fin D → Bool)
    (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) (j : MeasuringIndex B q)
    (i : Fin s) : measuringProjected mode t a S θ j (extraAxis (.inr i))=0 := by
  rcases j with j|u|⟨i,b⟩
  · rfl
  · rfl
  · cases mode <;> rfl

theorem measuringSquare_nonneg (mode : Option Bool) (y : MeasureSpace B q D r s) (K t r₂ : ℝ)
    (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) (j : MeasuringIndex B q)
    (h : normSq (measuringProjected (s:=s) mode t a S θ j) ≤ measuringNorm mode K t r₂ D j) :
    0 ≤ measuringSquare mode y K t r₂ a S θ j := by
  rw [measuringSquare,measurementSquare_eq_dist]
  exact add_nonneg (squaredDistance_nonneg _ _) (sub_nonneg.mpr h)

theorem measuringSquare_base (mode : Option Bool) (y : MeasureSpace B q D r s) (K t r₂ : ℝ)
    (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) (j : Fin B) :
    measuringSquare mode y K t r₂ a S θ (.inl j) = squaredDistance y (measurementBase t j) := by
  change measurementSquare y (measurementBase t j) (t^2) = _
  rw [measurementSquare_eq_dist]
  simp [measurementBase,normSq,grid_dot,spike_norm_sq,grid_dot_zero]

theorem measuringSquare_copy (mode : Option Bool) (y : MeasureSpace B q D r s) (K t r₂ : ℝ)
    (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) :
    measuringSquare mode y K t r₂ a S θ (.inr (.inl ())) = K+measurementOffsetCopy y a t r₂ := by
  simp [measuringSquare,measuringProjected,measuringNorm,measurementSquare,measurementOffsetCopy,measurementCopyNorm]
  ring

theorem measuringSquare_row (y : MeasureSpace B q D r s) (K t r₂ : ℝ) (a : Fin D → Bool)
    (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) (i : Fin q) (b : Bool) :
    measuringSquare (some false) y K t r₂ a S θ (.inr (.inr (i,b))) =
      K+measurementOffsetRow y a (S i) i t r₂ := by
  simp [measuringSquare,measuringProjected,measuringNorm,measurementSquare,measurementOffsetRow,
    measurementRowNorm,measurementCopyNorm,measuringDirection]
  ring

theorem measuringSquare_pair (y : MeasureSpace B q D r s) (K t r₂ : ℝ) (ht : 0 ≤ t) (a : Fin D → Bool)
    (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) (i : Fin q) :
    min (measuringSquare (some true) y K t r₂ a S θ (.inr (.inr (i,true))))
        (measuringSquare (some true) y K t r₂ a S θ (.inr (.inr (i,false)))) =
      K+measurementOffsetRow y a (S i) i t r₂-measurementReduction y (θ i) t := by
  change min (measurementSquare y (measurementRow t a (S i) i (t • θ i)) _)
    (measurementSquare y (measurementRow t a (S i) i ((-t) • θ i)) _) = _
  change min (measurementSquare y (measurementRow t a (S i) i (t • θ i)) (measurementRowNorm K t r₂ D))
    (measurementSquare y (measurementRow t a (S i) i ((-t) • θ i)) (measurementRowNorm K t r₂ D)) = _
  rw [measurementSquare_row_pair y a (S i) i (θ i) t (measurementRowNorm K t r₂ D) ht]
  change measuringSquare (some false) y K t r₂ a S θ (.inr (.inr (i,true)))-_ = _
  rw [measuringSquare_row]
  rfl

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
variable {B q D r s : ℕ}
theorem measuring_pow_from_sq {d : ℕ} (x c : Euclidean d) (z : ℝ) :
    euclideanDistance x c ^ z = squaredDistance x c ^ (z/2) := by
  rw [euclideanDistance,Real.sqrt_eq_rpow,← Real.rpow_mul (squaredDistance_nonneg _ _)]
  congr 1; ring

/-- All six priced comparisons have the same family of at most B+2q+1
legal centers; lowering the reference price only changes the price vector. -/
theorem measuringQuery_comparison [NeZero B] [NeZero q] [NeZero D] {k : ℕ}
    (m : (Fin r → Bool) → ℕ) (ε z K t ξ τ β l : ℝ) (mode : Option Bool)
    (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ)
    (hθ : ∀ i, normSq (θ i)=1) (he : 0 < ε) (he₁ : ε < 1) (ht : 2 ≤ t)
    (hB : (B:ℝ) ≤ t^2) (hr : 2+ξ^2+τ^2 ≤ 4) (hK : 20000*t^2*(D:ℝ)^2 ≤ K) (hk : B+2*q+1 ≤ k)
    (Q : WeightedPointSet (Euclidean (Fintype.card (RealizedGridAxis B q D r s))))
    (hc : IsCapacitatedCoreset (WeightedPointSet.ofFinset (gridInput s m t ξ τ)) Q k z ε)
    (hs : Q.supportSize < s) :
    let P := WeightedPointSet.ofFinset (gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ)
    let w := fun y j => (measuringSquare mode (fromCoordinates y) K t (2+ξ^2+τ^2) a S θ j)^(z/2)
    let price := measuringIndexPrice (B:=B) (q:=q) mode β l
    let f := fun y => finiteMin (fun j => w y j+price j)
    ∀ budget : Euclidean (Fintype.card (RealizedGridAxis B q D r s)) → ℝ,
      (∀ y ∈ P.support, ∀ j, (1-ε)*w y j+price j= finiteMin (fun i => (1-ε)*w y i+price i) →
        w y j ≤ budget y) → |Q.sum f-P.sum f| ≤ ε*P.sum budget := by
  intro P w price f budget hbudget
  obtain ⟨e,he₀,hP,hQ,horth⟩ := measurementReserve m t ξ τ Q hs
  let c j := measuringProjected (s:=s) mode t a S θ j
  let N := measuringNorm (B:=B) (q:=q) mode K t (2+ξ^2+τ^2) D
  have hn j := measuringIndex_height (s:=s) mode K t (2+ξ^2+τ^2) a S θ hθ ht hB hr hK j
  apply measured_family_comparison he he₁ hc (measuringIndex_limit hk)
    (fun j => prescribedCenter e (toCoordinates (c j)) (N j)) price w budget _ hbudget
  intro y hy j
  have hi : dot y e=0 := hy.elim (fun h => hP y (by simpa [P] using h)) (hQ y)
  have hy' := toCoordinates_fromCoordinates (V:=RealizedGridAxis B q D r s) y
  rw [measuring_pow_from_sq,prescribedCenter_square _ _ _ _ he₀ (horth (c j) (measuringIndex_orthogonal mode t a S θ j))
    hi (by simpa only [normSq_toCoordinates] using hn j)]
  change (measurementSquare y (toCoordinates (c j)) (N j))^(z/2) =
    (measurementSquare (fromCoordinates y) (c j) (N j))^(z/2)
  conv_lhs => rw [← hy']
  simp only [measurementSquare,normSq_toCoordinates,dot_toCoordinates]

theorem measureMinBool (f : Bool → ℝ) : finiteMin f= min (f true) (f false) :=
  le_antisymm (le_min (finiteMin_le _ _) (finiteMin_le _ _))
    (le_finiteMin _ _ fun b => by cases b <;> simp)

theorem measureMinPower {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (α : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hα : 0 ≤ α) :
    finiteMin (fun i => f i^α)=(finiteMin f)^α := by
  obtain ⟨i,hi⟩ := finiteMin_attained f
  refine le_antisymm ((finiteMin_le _ i).trans_eq (congrArg (fun v : ℝ => v^α) hi)) ?_
  exact le_finiteMin _ _ fun j => Real.rpow_le_rpow (le_finiteMin _ _ hf) (finiteMin_le _ j) hα

theorem measureMinPair {I : Type*} [Fintype I] [Nonempty I]
    (b : Fin B → ℝ) [NeZero B] (s : ℝ) (w : I → Bool → ℝ) (β l rowPrice : ℝ) :
    finiteMin (Sum.elim b (Sum.elim (fun _ : Unit => s+β-l)
      (fun x : I×Bool => w x.1 x.2+rowPrice))) =
      min (min (finiteMin b) (s+β-l)) (finiteMin (fun i => min (w i true) (w i false)+rowPrice)) := by
  let f := Sum.elim b (Sum.elim (fun _ : Unit => s+β-l) (fun x : I×Bool => w x.1 x.2+rowPrice))
  apply le_antisymm
  · apply le_min
    · apply le_min
      · apply le_finiteMin
        intro j
        exact finiteMin_le f (.inl j)
      · exact finiteMin_le f (.inr (.inl ()))
    · apply le_finiteMin
      intro i
      by_cases h : w i true ≤ w i false
      · rw [min_eq_left h]; exact finiteMin_le f (.inr (.inr (i,true)))
      · rw [min_eq_right (le_of_not_ge h)]; exact finiteMin_le f (.inr (.inr (i,false)))
  · apply le_finiteMin
    rintro (j|u|⟨i,b'⟩)
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (finiteMin_le _ j))
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · apply (min_le_right _ _).trans ((finiteMin_le _ i).trans _)
      cases b' <;> simp

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
variable {B q D r s : ℕ}

def gridPointMap {m : (Fin r → Bool) → ℕ} (t ξ τ : ℝ)
    (v : GridGroup B q D × PatternSite r m) := toCoordinates (gridSite (s:=s) t ξ τ v.1 v.2)

theorem gridPointMap_injective [NeZero D] (m : (Fin r → Bool) → ℕ) (t ξ τ : ℝ)
    (ht : 2 ≤ t) (hξ : 0 < ξ) (hτ : 0 < τ) :
    Function.Injective (@gridPointMap B q D r s m t ξ τ) := by
  classical
  have h := gridInput_card (B:=B) (q:=q) (D:=D) s m t ξ τ ht hξ hτ
  have he : gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ =
      univ.image (@gridPointMap B q D r s m t ξ τ) := by
    ext y
    rw [gridInput_eq_image]
    simp only [mem_image,gridPointMap]
  rw [he] at h
  have h' : (univ.image (@gridPointMap B q D r s m t ξ τ)).card=
      (univ : Finset (GridGroup B q D × PatternSite r m)).card := by simpa only [card_univ,gridPointMap,gridIndexCount] using h
  exact fun _ _ h => card_image_iff.mp h' (mem_univ _) (mem_univ _) h

def inputCopySet (m : (Fin r → Bool) → ℕ) (t ξ τ : ℝ) (a : Fin D → Bool) :
    Set (Euclidean (Fintype.card (RealizedGridAxis B q D r s))) :=
  {y | ∃ g : GridGroup B q D, ∃ v : PatternSite r m, g.1= a ∧ gridPointMap t ξ τ (g,v)= y}

theorem inputCopySet_mem [NeZero D] {m : (Fin r → Bool) → ℕ} (t ξ τ : ℝ)
    (ht : 2 ≤ t) (hξ : 0 < ξ) (hτ : 0 < τ) (g : GridGroup B q D) (v : PatternSite r m) (a : Fin D → Bool) :
    gridPointMap (s:=s) t ξ τ (g,v) ∈ inputCopySet m t ξ τ a ↔ g.1= a := by
  constructor
  · rintro ⟨g',v',h,hh⟩
    have hv := gridPointMap_injective m t ξ τ ht hξ hτ hh
    have hg : g'= g := congrArg Prod.fst hv
    simpa [hg] using h
  · exact fun h => ⟨g,v,h,rfl⟩

attribute [local instance] Classical.propDecidable

theorem inputCopy_budget [NeZero D] (m : (Fin r → Bool) → ℕ) (t ξ τ : ℝ)
    (ht : 2 ≤ t) (hξ : 0 < ξ) (hτ : 0 < τ) (a : Fin D → Bool) (base extra : ℝ) :
    let P := WeightedPointSet.ofFinset (gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ)
    P.sum (fun y => base+if y ∈ inputCopySet m t ξ τ a then extra else 0) =
      P.mass*(base+extra/(2:ℝ)^D) := by
  classical
  intro P
  have hP : P = WeightedPointSet.ofFinset (WeightedPointSet.indexedSites (@gridPointMap B q D r s m t ξ τ)) :=
    congrArg WeightedPointSet.ofFinset (by
      ext y
      rw [gridInput_eq_image]
      simp only [WeightedPointSet.indexedSites,mem_image,gridPointMap])
  have hm : P.mass = (Fintype.card (GridGroup B q D × PatternSite r m):ℝ) := by
    change (WeightedPointSet.ofFinset _).mass=_
    rw [WeightedPointSet.ofFinset_mass,gridInput_card _ _ _ _ _ ht hξ hτ]; rfl
  rw [hm,hP,WeightedPointSet.ofIndexed_sum _ (gridPointMap_injective m t ξ τ ht hξ hτ)]
  simp_rw [Fintype.sum_prod_type, inputCopySet_mem t ξ τ ht hξ hτ]
  simp only [GridGroup,Fintype.sum_prod_type,Finset.sum_add_distrib,Finset.sum_const,card_univ,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp [sum_ite_irrel, sum_add_distrib,mul_ite,ite_mul,Prod.fst] <;> field_simp <;> ring

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
variable {B q D r s : ℕ}
def measuringBaseline [NeZero B] (y : MeasureSpace B q D r s) (t α : ℝ) : ℝ :=
  (nearestDistance (fun j => toCoordinates (measurementBase (B:=B) (q:=q) (D:=D) (r:=r) (s:=s) t j)) (toCoordinates y))^(2*α)

def measuringRefValue (y : MeasureSpace B q D r s) (a : Fin D → Bool) (K t r₂ α : ℝ) :=
  (K+measurementOffsetCopy y a t r₂)^α
def measuringRowValue (y : MeasureSpace B q D r s) (a : Fin D → Bool) (K t r₂ α : ℝ)
    (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) (mode : Bool) (i : Fin q) :=
  (K+measurementOffsetRow y a (S i) i t r₂ - (if mode then measurementReduction y (θ i) t else 0))^α

def measuringValue [NeZero B] (mode : Option Bool) (y : MeasureSpace B q D r s) (K t r₂ α β l : ℝ)
    (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) :=
  let b := measuringBaseline y t α
  let v := measuringRefValue y a K t r₂ α
  match mode with
  | none => measuringReference b v β l
  | some h => measuringRows b v β l (measuringRowValue y a K t r₂ α S θ h)

theorem measuringBaseline_eq [NeZero B] (y : MeasureSpace B q D r s) (t α : ℝ) (hα : 0 ≤ α) :
    finiteMin (fun j : Fin B => squaredDistance y (measurementBase t j)^α) = measuringBaseline y t α := by
  let c (j : Fin B) := toCoordinates (measurementBase (q:=q) (D:=D) (r:=r) (s:=s) t j)
  have hj (j : Fin B) : squaredDistance y (measurementBase t j)^α= euclideanDistance (toCoordinates y) (c j)^(2*α) := by
    rw [measuring_pow_from_sq,squaredDistance_toCoordinates,show 2*α/2=α by ring]
  simp_rw [hj]
  exact measureMinPower _ _ (fun _ => euclideanDistance_nonneg _ _) (by linarith)

theorem measuringValue_eq_query [NeZero B] [NeZero q] (mode : Option Bool)
    (y : MeasureSpace B q D r s) (K t r₂ α β l : ℝ) (a : Fin D → Bool)
    (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) (ht : 0 ≤ t) (hα : 0 ≤ α)
    (hn : ∀ j, 0 ≤ measuringSquare mode y K t r₂ a S θ j) :
    finiteMin (fun j => (measuringSquare mode y K t r₂ a S θ j)^α+measuringIndexPrice mode β l j) =
      measuringValue mode y K t r₂ α β l a S θ := by
  let c (j : Fin B) := squaredDistance y (measurementBase t j)^α
  let v := measuringRefValue y a K t r₂ α
  let w (i : Fin q) (b : Bool) := (measuringSquare mode y K t r₂ a S θ (.inr (.inr (i,b))))^α
  let β' := if mode.isSome then β else β-l
  have hj (j : MeasuringIndex B q) :
      (measuringSquare mode y K t r₂ a S θ j)^α+measuringIndexPrice mode β l j =
      Sum.elim c (Sum.elim (fun _ : Unit => v+β-l) (fun x : Fin q×Bool => w x.1 x.2+β')) j := by
    rcases j with j|u|⟨i,b⟩
    · simp [measuringSquare_base,measuringIndexPrice,c]
    · cases u
      simp [measuringSquare_copy,measuringIndexPrice,v,measuringRefValue]; ring
    · rfl
  rw [finiteMin_congr' hj]
  have hsplit := measureMinPair c v w β l β'
  rw [hsplit,show finiteMin c = measuringBaseline y t α from measuringBaseline_eq y t α hα]
  cases mode with
  | none =>
    have he (i : Fin q) (b : Bool) : w i b= v := by
      dsimp only [w,v,measuringRefValue]
      change (measuringSquare none y K t r₂ a S θ (.inr (.inl ())))^α=_
      rw [measuringSquare_copy]
    simp_rw [he,min_self]
    change min (min _ (v+β-l)) (finiteMin (fun _ : Fin q => v+(β-l))) = min _ (v+β-l)
    apply min_eq_left; apply le_finiteMin; intro i
    linarith [min_le_right (measuringBaseline y t α) (v+β-l)]
  | some h =>
    change min _ (finiteMin _) = min _ (finiteMin _)
    congr 1
    apply finiteMin_congr'
    intro i
    change min (w i true) (w i false)+β= measuringRowValue y a K t r₂ α S θ h i+β
    congr 1
    cases h with
    | false => simp [w,measuringSquare_row,measuringRowValue]
    | true =>
      let raw (b : Bool) := measuringSquare (some true) y K t r₂ a S θ (.inr (.inr (i,b)))
      calc
        _ = finiteMin (fun b => raw b^α) := (measureMinBool _).symm
        _ = (finiteMin raw)^α := measureMinPower raw α (fun b => hn _) hα
        _ = _ := by rw [measureMinBool,show min (raw true) (raw false)=_ from measuringSquare_pair y K t r₂ ht a S θ i]; rfl

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real
variable {B q D r s : ℕ}
def offsetsAt (y : MeasureSpace B q D r s) (t r₂ : ℝ) (a : Fin D → Bool)
    (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) : MeasuringOffsets (Fin q) :=
  ⟨measurementOffsetCopy y a t r₂,fun i => measurementOffsetRow y a (S i) i t r₂,
    fun i => measurementReduction y (θ i) t⟩

theorem measuring_large_auxiliary (mode : Option Bool) (y : MeasureSpace B q D r s)
    (K t r₂ : ℝ) (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ)
    (ht : 0 ≤ t) (href : 500*t ≤ measurementOffsetCopy y a t r₂)
    (hrow : ∀ i, 500*t ≤ measurementOffsetRow y a (S i) i t r₂-measurementReduction y (θ i) t)
    (j : Unit ⊕ Fin q × Bool) :
    K+500*t ≤ measuringSquare mode y K t r₂ a S θ (.inr j) := by
  rcases j with ⟨⟩|⟨i,b⟩
  · rw [measuringSquare_copy]; linarith
  · cases mode with
    | none =>
      change _ ≤ measuringSquare none y K t r₂ a S θ (.inr (.inl ()))
      rw [measuringSquare_copy]; linarith
    | some h =>
      cases h with
      | false =>
        rw [measuringSquare_row]
        have h₀ : 0 ≤ measurementReduction y (θ i) t := mul_nonneg (by linarith) (abs_nonneg _)
        linarith [hrow i]
      | true =>
        have hm := measuringSquare_pair y K t r₂ ht a S θ i
        have hlow : K+500*t ≤ min (measuringSquare (some true) y K t r₂ a S θ (.inr (.inr (i,true))))
            (measuringSquare (some true) y K t r₂ a S θ (.inr (.inr (i,false)))) := by
          rw [hm]
          linarith only [hrow i]
        cases b
        · exact hlow.trans (min_le_right _ _)
        · exact hlow.trans (min_le_left _ _)

theorem measuringPrice_aux (mode : Option Bool) (β l L : ℝ) (hl : l ≤ L) (hL : 0 ≤ L)
    (j : Unit ⊕ Fin q × Bool) : β-L ≤ measuringIndexPrice (B:=B) mode β l (.inr j) := by
  rcases j with ⟨⟩|x
  · change β-L ≤ β-l; linarith
  · cases mode <;> simp [measuringIndexPrice] <;> linarith

/-- Before adding prices the chosen auxiliary cost on the active input copy
is at most the baseline plus three times the unshifted upper level. -/
theorem measuring_active_budget {α K t r₂ ε u price : ℝ} (hα : 0 < α)
    (hK : 0 < K) (ht : 0 < t) (hε : ε < 1/4) (hr₂ : 0 ≤ r₂)
    (hp : measurementPrice α r₂ K t-measurementCap α K t ≤ price)
    (hchoose : (1-ε)*u+price ≤ (1-ε)*r₂^α) :
    u ≤ r₂^α+3*(K+128*t)^α := by
  dsimp only [measurementPrice,measurementCap] at hp
  by_contra! h
  have hq := mul_lt_mul_of_pos_left h (by linarith : 0 < 1-ε)
  have hpow := Real.rpow_pos_of_pos (show 0 < K+128*t by linarith) α
  nlinarith only [hchoose,hp,hq,Real.rpow_nonneg hr₂ α,Real.rpow_nonneg hK.le α,
    mul_nonneg (by linarith : 0 ≤ 1/4-ε) hpow.le,hpow]

attribute [local instance] Classical.propDecidable
/-- Equation (32) for one of the six genuine priced comparisons.
Only the active input copy can incur the large unpriced assignment cost. -/
theorem measurement_priced_input [NeZero B] [NeZero q] [NeZero D] {k : ℕ}
    (m : (Fin r → Bool) → ℕ) (t ξ τ η α ε K l : ℝ) (mode : Option Bool)
    (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ)
    (hθ : ∀ i, normSq (θ i)=1) (ht : 2 ≤ t) (hB : (B:ℝ) ≤ t^2)
    (hξ₀ : 0 < ξ) (hξ : ξ^2 ≤ 1) (hτ₀ : 0 < τ) (hτ : τ^2 ≤ 1)
    (hη₀ : 0 ≤ η) (hη : η ≤ 1) (hsmall : η*(D:ℝ) ≤ 1/1000000) (hxη : ξ+η ≤ 1/64)
    (hα : 0 < α) (he : 0 < ε) (he₁ : ε < 1/4) (hK : 20000*t^2*(D:ℝ)^2 ≤ K)
    (hk : B+2*q+1 ≤ k) (hL : 0 ≤ measurementCap α K t) (hl : l ≤ measurementCap α K t)
    (herr : ε*(K+500*t)^α ≤ t*measurementSlope α K)
    (hgap : measurementCap α K t+2*t*measurementSlope α K ≤ (K+500*t)^α-(K+128*t)^α)
    (Q : WeightedPointSet (Euclidean (Fintype.card (RealizedGridAxis B q D r s))))
    (hc : IsCapacitatedCoreset (WeightedPointSet.ofFinset (gridInput s m t ξ τ)) Q k (2*α) ε)
    (hs : Q.supportSize < s) :
    let P := WeightedPointSet.ofFinset (gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ)
    let r₂ := 2+ξ^2+τ^2
    let f := fun y => measuringValue mode (fromCoordinates (V:=RealizedGridAxis B q D r s) y)
      K t r₂ α (measurementPrice α r₂ K t) l a S θ
    |Q.sum f-P.sum f| ≤ ε*P.mass*(r₂^α+3*(K+128*t)^α/(2:ℝ)^D) := by
  intro P r₂ f
  let β := measurementPrice α r₂ K t
  let L := measurementCap α K t
  let extra := 3*(K+128*t)^α
  let w (y : MeasureSpace B q D r s) (j : MeasuringIndex B q) := measuringSquare mode y K t r₂ a S θ j ^ α
  let price := measuringIndexPrice (B:=B) (q:=q) mode β l
  let budget y := r₂^α+if y ∈ inputCopySet (B:=B) (q:=q) (D:=D) (s:=s) m t ξ τ a then extra else 0
  have hr : r₂ ≤ 4 := by dsimp [r₂]; linarith
  have hr₀ : 0 ≤ r₂ := by dsimp [r₂]; positivity
  have ht₀ : 0 < t := by linarith
  have hD₀ : (0:ℝ)< D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hK₀ : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hsquare (y : MeasureSpace B q D r s) (j : MeasuringIndex B q) := measuringSquare_nonneg mode y K t r₂ a S θ j
    (measuringIndex_height mode K t r₂ a S θ hθ ht hB hr hK j)
  have h := measuringQuery_comparison m ε (2*α) K t ξ τ β l mode a S θ hθ he (by linarith) ht
    hB hr hK hk Q hc hs budget
  simp only [show 2*α/2=α by ring] at h
  have hcomp : |Q.sum f-P.sum f| ≤ ε*P.sum budget := by
    have heq (T : WeightedPointSet _) :
        T.sum (fun y => finiteMin (fun j => w (fromCoordinates y) j+price j))= T.sum f := by
      apply weighted_sum_congr
      intro y _
      exact measuringValue_eq_query mode _ K t r₂ α β l a S θ ht₀.le hα.le (hsquare _)
    rw [← heq Q,← heq P]
    apply h
    intro y hy j hj
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp (show y ∈ gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ by simpa using hy)
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    let p := gridSite (s:=s) t ξ τ g v
    have hcoord : fromCoordinates (V:=RealizedGridAxis B q D r s) (toCoordinates p)= p := by
      funext j; simp [toCoordinates,fromCoordinates]
    change (1-ε)*w (fromCoordinates (toCoordinates p)) j+price j =
      finiteMin (fun i => (1-ε)*w (fromCoordinates (toCoordinates p)) i+price i) at hj
    change w (fromCoordinates (toCoordinates p)) j ≤ budget (toCoordinates p)
    simp only [hcoord] at hj ⊢
    have hbase : w p (.inl g.2.2)= r₂^α := by
      simp [w,measuringSquare_base,p,measurementBase_square,r₂]
    have hmin := (le_of_eq hj).trans (finiteMin_le _ (.inl g.2.2))
    change (1-ε)*w p j+price j ≤ (1-ε)*w p (.inl g.2.2)+0 at hmin
    rw [hbase,add_zero] at hmin
    have hmem := inputCopySet_mem (s:=s) t ξ τ ht hξ₀ hτ₀ g v a
    change w p j ≤ r₂^α+(if gridPointMap t ξ τ (g,v) ∈ inputCopySet m t ξ τ a then extra else 0)
    rcases j with j|j
    · change (1-ε)*w p (.inl j)+0 ≤ _ at hmin
      have hcost : w p (.inl j) ≤ r₂^α := by
        exact (le_of_mul_le_mul_left (by simpa only [add_zero] using hmin) (by linarith : 0 < 1-ε))
      apply hcost.trans
      apply le_add_of_nonneg_right
      split
      · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
      · exact le_rfl
    · have hprice := measuringPrice_aux (B:=B) mode β l L hl hL j
      by_cases hcopy : g.1= a
      · rw [if_pos (hmem.mpr hcopy)]
        exact measuring_active_budget hα hK₀ ht₀ he₁ hr₀ hprice hmin
      · obtain ⟨hrc,hrw⟩ := measurementNear_chart g v a S θ p t ξ τ η ht hB hξ₀.le hξ hτ hη hsmall hxη hθ
          (by simpa [p] using hη₀)
        let u := offsetsAt p t r₂ a S θ
        obtain ⟨hcr,hcw⟩ := (measurement_discrimination t (copyGap g.1 a t) ht₀ g.2.2 g.2.1 S u hrc hrw).2
          (copyGap_other hcopy t ht₀.le)
        let sq := measuringSquare mode p K t r₂ a S θ (.inr j)
        have hsq : K+500*t ≤ sq := measuring_large_auxiliary mode p K t r₂ a S θ ht₀.le hcr hcw j
        have hbad := measurement_discount_inactive (r₂:=r₂) (v:=sq-K) (l:=L) hα ht₀ hK₀ he.le
          (by linarith) hr₀ (by linarith) le_rfl herr hgap
        rw [show K+(sq-K)= sq by ring] at hbad
        change (1-ε)*(sq^α)+price (.inr j) ≤ _ at hmin
        change β-L ≤ price (.inr j) at hprice
        change (1-ε)*r₂^α < (1-ε)*sq^α+β-L at hbad
        linarith
  have hb := inputCopy_budget (B:=B) (q:=q) (s:=s) m t ξ τ ht hξ₀ hτ₀ a (r₂^α) extra
  change P.sum budget = _ at hb
  rw [hb] at hcomp
  simpa only [extra,mul_assoc] using hcomp
end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
variable {B q D r s : ℕ}
/-- U is independent of all row directions and column choices. -/
def gridU [NeZero B] (y : MeasureSpace B q D r s) (a : Fin D → Bool) (K t r₂ α : ℝ) :=
  measuringU (measuringBaseline y t α) (measuringRefValue y a K t r₂ α) (measurementPrice α r₂ K t)
    (measurementCap α K t)
def gridDelta [NeZero B] (y : MeasureSpace B q D r s) (a : Fin D → Bool) (K t r₂ α : ℝ)
    (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) :=
  measuringDelta (measuringBaseline y t α) (measuringRefValue y a K t r₂ α)
    (measurementPrice α r₂ K t) (measurementCap α K t)
    (measuringRowValue y a K t r₂ α S θ false) (measuringRowValue y a K t r₂ α S θ true)

theorem gridUDelta_bounds [NeZero B] [NeZero q] (y : MeasureSpace B q D r s) (a : Fin D → Bool)
    (K t r₂ α : ℝ) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ)
    (ht : 0 ≤ t) (hα : 0 ≤ α) (hL : 0 ≤ measurementCap α K t)
    (hn : ∀ i, 0 ≤ K+measurementOffsetRow y a (S i) i t r₂-measurementReduction y (θ i) t) :
    0 ≤ gridU y a K t r₂ α ∧ gridU y a K t r₂ α ≤ measurementCap α K t ∧
    0 ≤ gridDelta y a K t r₂ α S θ ∧ gridDelta y a K t r₂ α S θ ≤ gridU y a K t r₂ α := by
  obtain ⟨hu,hu'⟩ := measuringU_bounds (measuringBaseline y t α) (measuringRefValue y a K t r₂ α)
    (measurementPrice α r₂ K t) _ hL
  refine ⟨hu,hu',measuringDelta_bounds _ _ _ _ _ _ hL ?_⟩
  intro i
  simp only [measuringRowValue,if_true,Bool.false_eq_true,if_false,sub_zero]
  exact Real.rpow_le_rpow (hn i) (by dsimp [measurementReduction]; nlinarith [mul_nonneg ht (abs_nonneg (dot y (measurementPattern (θ i))))]) hα

/-- Equations (30) and (31) in a near group. The recovered shift and the
projection reduction are independent of the level K. -/
theorem measurement_read_near [NeZero B] [NeZero q] [NeZero D] {m : (Fin r → Bool) → ℕ}
    (g : GridGroup B q D) (v : PatternSite r m) (y : MeasureSpace B q D r s)
    (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ)
    (t ξ τ η α K : ℝ) (ht : 2 ≤ t) (hB : (B:ℝ) ≤ t^2)
    (hξ₀ : 0 ≤ ξ) (hξ : ξ^2 ≤ 1) (hτ : τ^2 ≤ 1) (hη : η ≤ 1)
    (hsmall : η*(D:ℝ) ≤ 1/1000000) (hxη : ξ+η ≤ 1/64) (hθ : ∀ i, normSq (θ i)=1)
    (hy : euclideanDistance (toCoordinates y) (toCoordinates (gridSite t ξ τ g v)) ≤ η)
    (hα : 0 < α) (hK : t ≤ K) (hL : 0 ≤ measurementCap α K t)
    (hcap : (K+t)^α-(K-t)^α ≤ measurementCap α K t)
    (hactive : 2*t*measurementSlope α K ≤ (K+128*t)^α-(K+t)^α)
    (hoff : measurementCap α K t+2*t*measurementSlope α K ≤ (K+500*t)^α-(K+128*t)^α)
    (hb : |measuringBaseline y t α-(2+ξ^2+τ^2)^α| ≤ t*measurementSlope α K) :
    let r₂ := 2+ξ^2+τ^2
    let h := measurementOffsetRow y a (S g.2.1) g.2.1 t r₂
    let u := measurementReduction y (θ g.2.1) t
    gridU y a K t r₂ α = (if g.1= a then measurementCap α K t else 0) ∧
      gridDelta y a K t r₂ α S θ = (if g.1= a ∧ g.2.2 ∈ S g.2.1 then
        (K+h)^α-(K+h-u)^α else 0) ∧
      (g.1= a → g.2.2 ∈ S g.2.1 → |h| ≤ t ∧ |h-u| ≤ t ∧ 0 ≤ u ∧ u ≤ 2*t) := by
  intro r₂ h u
  let U := offsetsAt y t r₂ a S θ
  let L := measurementCap α K t
  let β := measurementPrice α r₂ K t
  let b := measuringBaseline y t α
  let vref := measuringRefValue y a K t r₂ α
  let w₀ := measuringRowValue y a K t r₂ α S θ false
  let w₁ := measuringRowValue y a K t r₂ α S θ true
  have ht₀ : 0 < t := by linarith
  obtain ⟨hr,hw⟩ := measurementNear_chart g v a S θ y t ξ τ η ht hB hξ₀ hξ hτ hη hsmall hxη hθ hy
  obtain ⟨hmain,hother⟩ := measurement_discrimination t (copyGap g.1 a t) ht₀ g.2.2 g.2.1 S U hr hw
  obtain ⟨hpriceA,hpriceB⟩ := measurementPrice_margins hα ht₀ hK hb hL hactive hoff
  have h₀ i : w₀ i=(K+U.row i)^α := by simp [w₀,measuringRowValue,U,offsetsAt]
  have h₁ i : w₁ i=(K+U.row i-U.reduction i)^α := by rfl
  have hred i : 0 ≤ U.reduction i := (hw i).2.1
  have hpow {x y : ℝ} (hx : -t ≤ x) (hxy : x ≤ y) : (K+x)^α ≤ (K+y)^α :=
    Real.rpow_le_rpow (by linarith) (by linarith) hα.le
  change measuringU b vref β L = _ ∧ measuringDelta b vref β L w₀ w₁ = _ ∧ _
  by_cases hcopy : g.1= a
  · obtain ⟨hr₀,hr₁,hs,hn⟩ := hmain (by rw [hcopy,copyGap_self])
    have hbr : vref+β ≤ b := hpriceA U.ref hr₀ hr₁
    rw [if_pos hcopy,measuring_active_reference b vref β L hL hbr]
    refine ⟨rfl,?_,?_⟩
    · by_cases sel : g.2.2 ∈ S g.2.1
      · rw [if_pos ⟨hcopy,sel⟩]
        obtain ⟨hx,hy,hmin₀,hmin₁⟩ := hs sel
        let i := g.2.1
        have hx' : -t ≤ U.row i := by linarith [hred i]
        have hw₁ : w₁ i ≤ w₀ i := by rw [h₀,h₁,add_sub_assoc]; exact hpow hx (by linarith [hred i])
        have hw₀ : w₀ i ≤ vref := by rw [h₀]; exact hpow hx' hy
        have hcap' : vref-w₁ i ≤ L := by
          have htop := hpow hr₀ hr₁
          have hbot := hpow (show -t ≤ -t by rfl) hx
          change (K+U.ref)^α-w₁ i ≤ _
          rw [h₁,add_sub_assoc]; simp only [← sub_eq_add_neg] at hbot
          linarith only [hcap,htop,hbot]
        have hminA (j : Fin q) : w₀ i ≤ w₀ j := by rw [h₀,h₀]; exact hpow hx' (hmin₀ j)
        have hminB (j : Fin q) : w₁ i ≤ w₁ j := by
          rw [h₁,h₁,add_sub_assoc,add_sub_assoc]; exact hpow hx (hmin₁ j)
        rw [measuring_selected b vref β L w₀ w₁ i hbr hL hw₁ hw₀ hcap' hminA hminB,h₀,h₁]; rfl
      · rw [if_neg (fun h => sel h.2)]
        apply measuring_unselected
        · intro j
          rw [h₀]
          exact hpow hr₀ ((hn sel j).trans (sub_le_self _ (hred j)))
        · intro j
          rw [h₁,add_sub_assoc]; exact hpow hr₀ (hn sel j)
    · intro _ sel
      obtain ⟨hx,hy,_,_⟩ := hs sel
      have hr' := hred g.2.1
      have hh := (hw g.2.1).2.2
      change |U.row g.2.1| ≤ t ∧ |U.row g.2.1-U.reduction g.2.1| ≤ t ∧ 0 ≤ U.reduction g.2.1 ∧ _
      exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨hx,by linarith⟩,hr',by linarith⟩
  · obtain ⟨href,hrow⟩ := hother (copyGap_other hcopy t ht₀.le)
    have hR := hpriceB U.ref href
    have hB' (j : Fin q) := hpriceB (U.row j-U.reduction j) (hrow j)
    have hw₁ (j : Fin q) : b ≤ w₁ j+β := by
      rw [h₁,add_sub_assoc]
      linarith only [hB' j,hL]
    have hw₀ (j : Fin q) : b ≤ w₀ j+β := by
      apply (hw₁ j).trans
      rw [h₀,h₁,add_sub_assoc]
      apply add_le_add _ le_rfl
      exact hpow (by linarith [hrow j]) (sub_le_self _ (hred j))
    obtain ⟨hu,hδ⟩ := measuring_off_copy b vref β L w₀ w₁ hL hR hw₀ hw₁
    simp [hcopy,hu,hδ]

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Real Finset

/-- The coefficient sums of (27), evaluated at the priced-comparison budget
and at the cap; these are the two terms of (34). -/
theorem measurement_coefficient_sums {α K₀ C A t : ℝ} {M : ℕ}
    (hK : 0 < K₀) (hA : K₀^α ≤ A) (hα : 0 < α) (ht : 0 ≤ t)
    (cert : InterpolationCertificate α K₀ C M)
    (hcap : ∀ j, measurementCap α (cert.level j) t ≤ 128*t*measurementSlope α (cert.level j)) :
    (∑ j, |cert.coefficient j| *(1+cert.level j^α/A)) ≤ 2*C*K₀^(1-α)*(M:ℝ)^2 ∧
      (∑ j, |cert.coefficient j| *measurementCap α (cert.level j) t) ≤ 128*α*C*t*M := by
  have hp := Real.rpow_pos_of_pos hK α
  have hA₀ := hp.trans_le hA
  have hprod : K₀^(1-α)*K₀^α = K₀ := by
    rw [← Real.rpow_add hK,sub_add_cancel,Real.rpow_one]
  have hC := cert.mass_bound
  have hcm : 0 ≤ C*K₀^(1-α)*(M:ℝ)^2 :=
    (sum_nonneg (fun _ _ => abs_nonneg _)).trans hC
  constructor
  · have he (j : Fin M) : |cert.coefficient j| *(1+cert.level j^α/A)=
        |cert.coefficient j|+(|cert.coefficient j| *cert.level j^α)/A := by ring
    simp_rw [he]
    rw [sum_add_distrib,← sum_div]
    have h := cert.cost_bound
    have hc : C*K₀*(M:ℝ)^2/A ≤ C*K₀^(1-α)*(M:ℝ)^2 := by
      apply (div_le_iff₀ hA₀).2
      apply le_trans _ (mul_le_mul_of_nonneg_left hA hcm)
      apply le_of_eq
      calc
        C*K₀*(M:ℝ)^2 = C*(K₀^(1-α)*K₀^α)*(M:ℝ)^2 := by rw [hprod]
        _ = C*K₀^(1-α)*(M:ℝ)^2*K₀^α := by ring
    have he' := (div_le_div_of_nonneg_right h hA₀.le).trans hc
    nlinarith only [hC,he']
  · have hh : (∑ j, |cert.coefficient j| *measurementCap α (cert.level j) t) ≤
        ∑ j, |cert.coefficient j| *(128*t*measurementSlope α (cert.level j)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcap j) (abs_nonneg _)
    apply hh.trans
    have hfun (j : Fin M) : |cert.coefficient j| *(128*t*measurementSlope α (cert.level j)) =
        (128*t*α)*(|cert.coefficient j| *cert.level j^(α-1)) := by unfold measurementSlope; ring
    simp_rw [hfun]
    rw [← mul_sum]
    have hh' := mul_le_mul_of_nonneg_left cert.derivative_bound (show 0 ≤ 128*t*α by positivity)
    nlinarith only [hh']

/-- Uniform lower bound for the measurement slope at z >= 1. The smallest
possible exponent alpha-1 is -1/2. -/
theorem measurement_min_slope {α K t F : ℝ} (hα : 1/2 ≤ α) (hK : 1 ≤ K)
    (ht : 0 < t) (hF : 0 < F) (hupper : K ≤ (t*F)^2) :
    1/(2*F) ≤ t*measurementSlope α K := by
  have h₀ := zero_lt_one.trans_le hK
  have ha := Real.rpow_le_rpow_of_exponent_le hK (by linarith : -(1/2:ℝ) ≤ α-1)
  rw [Real.rpow_neg h₀.le,← Real.sqrt_eq_rpow] at ha
  have hroot := Real.sqrt_le_sqrt hupper
  rw [Real.sqrt_sq (mul_nonneg ht.le hF.le)] at hroot
  have hs := Real.sqrt_pos.mpr h₀
  have ha' : 1/(t*F) ≤ K^(α-1) := by
    apply le_trans _ ha
    simpa only [one_div] using one_div_le_one_div_of_le hs hroot
  have hmul := mul_le_mul hα ha' (by positivity : (0:ℝ) ≤ 1/(t*F)) (by linarith)
  have h := mul_le_mul_of_nonneg_left hmul ht.le
  unfold measurementSlope
  calc
    1/(2*F) = t*(1/2*(1/(t*F))) := by field_simp
    _ ≤ _ := h

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real Finset
theorem measurement_baseline_stability {α R x η : ℝ} (hα : 1 ≤ 2*α) (hR : 0 ≤ R) (hR₁ : R ≤ 4)
    (hx : 0 ≤ x) (hη : η ≤ 1) (hclose : |x-sqrt R| ≤ η) :
    |x^(2*α)-R^α| ≤ (2*α*3^(2*α-1))*η := by
  have hS := Real.sqrt_nonneg R
  have hS' : sqrt R ≤ 2 := by nlinarith [Real.sq_sqrt hR]
  have hx' : x ≤ 3 := by linarith [(abs_le.mp hclose).2]
  have hder (y : ℝ) := Real.hasDerivAt_rpow_const (x:=y) (p:=2*α) (Or.inr hα)
  have hbound (y : ℝ) (hy : y ∈ Set.Icc 0 3) :
      ‖deriv (fun v : ℝ => v^(2*α)) y‖ ≤ 2*α*3^(2*α-1) := by
    rw [(hder y).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity [hy.1] : 0 ≤ 2*α*y^(2*α-1))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.1 hy.2 (by linarith)) (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => (hder y).differentiableAt) hbound
    (convex_Icc 0 3) (show sqrt R ∈ Set.Icc 0 3 by exact ⟨hS,by linarith⟩)
    (show x ∈ Set.Icc 0 3 from ⟨hx,hx'⟩)
  have he : (sqrt R)^(2*α) = R^α := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hR]; congr 1; ring
  simp only [Real.norm_eq_abs,he] at h
  exact h.trans (mul_le_mul_of_nonneg_left hclose (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)))

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {I X : Type*} [Fintype I]

/-- Integrating a function over a finite disjoint family and its complement.
This applies equally to the mass identity and to signed interpolated costs. -/
theorem weighted_partition_sum (Q : WeightedPointSet X) (s : I → Set X) (far : Set X)
    (hdis : ∀ i j, i≠j → Disjoint (s i) (s j))
    (hfar : ∀ x, x ∈ far ↔ ∀ i, x ∉ s i) (f : X → ℝ) :
    Q.sum f=(Q.restrict far).sum f+∑ i, (Q.restrict (s i)).sum f := by
  classical
  simp only [WeightedPointSet.restrict_sum]
  rw [Finset.sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ far
  · have hn := (hfar x).mp hx
    simp [hx,hn]
  · rw [hfar] at hx
    push_neg at hx
    obtain ⟨i,hi⟩ := hx
    have hsum : (∑ j, if x ∈ s j then Q.weight x*f x else 0)= Q.weight x*f x := by
      rw [sum_eq_single i,if_pos hi]
      · intro j _ hji
        exact if_neg (fun hj => Set.disjoint_left.mp (hdis j i hji) hj hi)
      · simp
    have hf := fun h => ((hfar x).mp h i) hi
    simp only [if_neg hf,zero_add]
    exact hsum.symm

/-- Pointwise relative interpolation error integrated on a single row group. -/
theorem interpolate_measure {α K₀ C t : ℝ} {M : ℕ} (cert : InterpolationCertificate α K₀ C M)
    (Q : WeightedPointSet X) (Δ : Fin M → X → ℝ) (u h : X → ℝ)
    (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hu : ∀ x ∈ Q.support, 0 ≤ u x ∧ u x ≤ 2*t)
    (hwindow : ∀ x ∈ Q.support, |h x| ≤ K₀/4 ∧ |h x-u x| ≤ K₀/4)
    (hreal : ∀ x ∈ Q.support, ∀ j, Δ j x=(cert.level j+h x)^α-(cert.level j+h x-u x)^α) :
    |(∑ j, cert.coefficient j*Q.sum (Δ j))-Q.sum u| ≤ C*2^(-(M:ℝ))*(2*t)*Q.mass := by
  have he : (∑ j, cert.coefficient j*Q.sum (Δ j))-Q.sum u =
      Q.sum (fun x => (∑ j, cert.coefficient j*Δ j x)-u x) := by
    rw [WeightedPointSet.sum_sub]
    congr 1
    simp only [WeightedPointSet.sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro j _
    ring
  rw [he]
  apply (Q.abs_sum_le _).trans
  calc
    _ ≤ Q.sum (fun _ => C*2^(-(M:ℝ))*(2*t)) := by
      apply Q.sum_mono
      intro x hx
      simp_rw [hreal x hx]
      exact (cert.recovery (h x) (u x) (hu x hx).1 (hwindow x hx).1 (hwindow x hx).2).trans
        (mul_le_mul_of_nonneg_left (hu x hx).2 (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)))
    _ = _ := by rw [WeightedPointSet.sum_const]; ring

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets.GroupGeometry
open Finset
variable {d : ℕ} {A I J : Type*} [Fintype A] [Fintype I] [Fintype J]
variable (G : GroupGeometry d A I J)

theorem measure_partition (Q : WeightedPointSet (Euclidean d)) (f : Euclidean d → ℝ) :
    Q.sum f = (G.farMeasure Q).sum f + ∑ a, ∑ i, ∑ j, (G.nearMeasure Q a i j).sum f := by
  let s (v : A × I × J) := G.near v.1 v.2.1 v.2.2
  have hh := weighted_partition_sum Q s (farFromInput G.input G.radius)
    (fun g h hn => G.disjoint_neighborhoods g h hn) (fun y => by
      rw [G.far_iff]; exact ⟨fun h ⟨a,i,j⟩ => h a i j,fun h a i j => h (a,i,j)⟩) f
  simpa only [Fintype.sum_prod_type,s,nearMeasure,farMeasure] using hh

def nearMass (Q : WeightedPointSet (Euclidean d)) (a : A) :=
  ∑ i, ∑ j, (G.nearMeasure Q a i j).mass

theorem mass_partition (Q : WeightedPointSet (Euclidean d)) :
    ∑ a, G.nearMass Q a = Q.mass-(G.farMeasure Q).mass := by
  have h := G.measure_partition Q (fun _ => 1)
  change Q.mass = (G.farMeasure Q).mass+∑ a, G.nearMass Q a at h
  linarith

theorem group_mem_near (a : A) (i : I) (j : J) {y : Euclidean d} (hy : y ∈ G.group a i j) :
    y ∈ G.near a i j := ⟨y,hy,by rw [euclideanDistance_self]; exact G.radius_pos.le⟩

theorem input_near_iff (a : A) (i : I) (j : J) {y : Euclidean d} (hy : y ∈ G.input) :
    y ∈ G.near a i j ↔ y ∈ G.group a i j := by
  refine ⟨?_,G.group_mem_near a i j⟩
  intro h
  obtain ⟨a',i',j',hj⟩ := G.covers_input y hy
  by_cases he : (a,i,j)=(a',i',j')
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact hj
  · exact False.elim (Set.disjoint_left.mp (G.disjoint_neighborhoods _ _ he) h (G.group_mem_near _ _ _ hj))

theorem inputNear_sum (a : A) (i : I) (j : J) (f : Euclidean d → ℝ) :
    (G.nearMeasure (WeightedPointSet.ofFinset G.input) a i j).sum f =
      (WeightedPointSet.ofFinset (G.group a i j)).sum f := by
  classical
  rw [nearMeasure,WeightedPointSet.restrict_sum,WeightedPointSet.ofFinset_support,
    WeightedPointSet.ofFinset_sum]
  calc
    _ = ∑ y ∈ G.input, if y ∈ G.group a i j then f y else 0 := by
      apply sum_congr rfl
      intro y hy
      rw [G.input_near_iff a i j hy,WeightedPointSet.ofFinset_weight,if_pos hy,one_mul]
      by_cases h : y ∈ G.group a i j <;> simp [h]
    _ = _ := by rw [← sum_filter]; congr 1; ext y; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨G.subset_input _ _ _ h,h⟩⟩

theorem inputFar_sum (f : Euclidean d → ℝ) :
    (G.farMeasure (WeightedPointSet.ofFinset G.input)).sum f = 0 := by
  rw [farMeasure,WeightedPointSet.restrict_sum]
  apply sum_eq_zero
  intro y hy
  rw [WeightedPointSet.ofFinset_support] at hy
  exact if_neg (fun h => (h y hy).not_ge (by rw [euclideanDistance_self]; exact G.radius_pos.le))

end CapacitatedCoresets.GroupGeometry
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {X : Type*} {M : ℕ}

def levelCombination (c : Fin M → ℝ) (Δ : Fin M → X → ℝ) (x : X) := ∑ l, c l*Δ l x

theorem levelCombination_sum (Q : WeightedPointSet X) (c : Fin M → ℝ) (Δ : Fin M → X → ℝ) :
    Q.sum (levelCombination c Δ)=∑ l, c l*Q.sum (Δ l) := by
  unfold levelCombination
  rw [weighted_sum_sum]
  simp only [WeightedPointSet.sum_const_mul]

theorem levelCombination_far (Q : WeightedPointSet X) (c : Fin M → ℝ) (Δ U : Fin M → X → ℝ)
    (h : ∀ l x, x ∈ Q.support → 0 ≤ Δ l x ∧ Δ l x ≤ U l x) :
    |Q.sum (levelCombination c Δ)| ≤ ∑ l, |c l| * Q.sum (U l) := by
  rw [levelCombination_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro l _
  rw [abs_mul, abs_of_nonneg (Q.sum_nonneg fun x hx => (h l x hx).1)]
  exact mul_le_mul_of_nonneg_left (Q.sum_mono fun x hx => (h l x hx).2) (abs_nonneg _)

theorem levelCombination_comparison (P Q : WeightedPointSet X) (c : Fin M → ℝ)
    (Δ : Fin M → X → ℝ) (err : Fin M → ℝ) (h : ∀ l, |Q.sum (Δ l)-P.sum (Δ l)| ≤ err l) :
    |Q.sum (levelCombination c Δ)-P.sum (levelCombination c Δ)| ≤ ∑ l, |c l| * err l := by
  rw [levelCombination_sum,levelCombination_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro l _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h l) (abs_nonneg _)

namespace GroupGeometry
variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq J]
variable {d : ℕ}
def selectedMoment (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d)) (a : A)
    (S : I → Finset J) (u : I → Euclidean d → ℝ) :=
  ∑ i, ∑ j ∈ S i, (G.nearMeasure Q a i j).sum (u i)

theorem near_combination_error (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d))
    (a : A) (S : I → Finset J) {t α K₀ C : ℝ} (cert : InterpolationCertificate α K₀ C M)
    (u h : I → Euclidean d → ℝ) (Δ U : Fin M → Euclidean d → ℝ) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hfar : ∀ l x, x ∈ (G.farMeasure Q).support → 0 ≤ Δ l x ∧ Δ l x ≤ U l x)
    (hread : ∀ a' i j x, x ∈ (G.nearMeasure Q a' i j).support → ∀ l,
      Δ l x = if a'= a ∧ j ∈ S i then (cert.level l+h i x)^α-(cert.level l+h i x-u i x)^α else 0)
    (hnear : ∀ i j, j ∈ S i → ∀ x ∈ (G.nearMeasure Q a i j).support,
      (0 ≤ u i x ∧ u i x ≤ 2*t) ∧ |h i x| ≤ K₀/4 ∧ |h i x-u i x| ≤ K₀/4) :
    |Q.sum (levelCombination cert.coefficient Δ)-G.selectedMoment Q a S u| ≤
      (∑ l, |cert.coefficient l| * (G.farMeasure Q).sum (U l)) +
        C*2^(-(M:ℝ))*(2*t)*G.nearMass Q a := by
  classical
  let f := levelCombination cert.coefficient Δ
  let res := C*2^(-(M:ℝ))*(2*t)
  let m := G.nearMeasure Q
  let target (a' : A) (i : I) (j : J) := if a'= a ∧ j ∈ S i then (m a' i j).sum (u i) else 0
  have hres : 0 ≤ res := by dsimp [res]; positivity
  have hcell (a' : A) (i : I) (j : J) : |(m a' i j).sum f-target a' i j| ≤
      if a'= a then res*(m a' i j).mass else 0 := by
    by_cases hsel : a'= a ∧ j ∈ S i
    · obtain ⟨rfl,hj⟩ := hsel
      simp only [target,if_pos (And.intro rfl hj),if_pos rfl]
      rw [show (m a' i j).sum f=_ from levelCombination_sum _ _ _]
      exact interpolate_measure cert (m a' i j) Δ (u i) (h i) hC ht
        (fun x hx => (hnear i j hj x hx).1) (fun x hx => (hnear i j hj x hx).2)
        (fun x hx l => (hread a' i j x hx l).trans (if_pos ⟨rfl,hj⟩))
    · have hf : (m a' i j).sum f=0 := by
        calc
          _ = (m a' i j).sum (fun _ => 0) := by
            apply weighted_sum_congr
            intro x hx
            have he l : Δ l x=0 := (hread a' i j x hx l).trans (if_neg hsel)
            simp [f,levelCombination,he]
          _ = 0 := (m a' i j).sum_zero
      simp only [target,if_neg hsel,hf,sub_zero,abs_zero]
      split
      · exact mul_nonneg hres (m a' i j).mass_nonneg
      · exact le_rfl
  have htarget : (∑ a', ∑ i, ∑ j, target a' i j) = G.selectedMoment Q a S u := by
    have h (a' : A) (i : I) (j : J) : target a' i j =
        if a'= a then (if j ∈ S i then (m a' i j).sum (u i) else 0) else 0 := by
      by_cases ha : a'= a <;> simp [target,ha]
    simp_rw [h]
    simp [sum_ite_irrel,selectedMoment,m]
  have hrhs : (∑ a', ∑ i, ∑ j, if a'= a then res*(m a' i j).mass else 0)= res*G.nearMass Q a := by
    simp [sum_ite_irrel,nearMass,m,mul_sum]
  have hδ : |(∑ a', ∑ i, ∑ j, (m a' i j).sum f)-G.selectedMoment Q a S u| ≤ res*G.nearMass Q a := by
    rw [← htarget,← hrhs,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro a' _
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun j _ => hcell a' i j
  have hf := levelCombination_far (G.farMeasure Q) cert.coefficient Δ U hfar
  change |Q.sum f-_| ≤ _
  rw [G.measure_partition Q f, add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add hf hδ)

end GroupGeometry
end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Real

def measurementWindowRadius (α : ℝ) := if h : 0 < α then (measurementPowerWindow α h).choose else 0

theorem measurementWindowRadius_spec {α : ℝ} (hα : 0 < α) :
    0 < measurementWindowRadius α ∧ measurementWindowRadius α ≤ 1/2 ∧
    ∀ K a b : ℝ, 0 < K → a ≤ b → (1-measurementWindowRadius α)*K ≤ a → b ≤ (1+measurementWindowRadius α)*K →
      (α*K^(α-1)/2)*(b-a) ≤ b^α-a^α ∧ b^α-a^α ≤ (2*α*K^(α-1))*(b-a) := by
  simpa only [measurementWindowRadius,dif_pos hα] using (measurementPowerWindow α hα).choose_spec

/-- Numeric conditions on the level interval. No geometric or coreset
comparison is part of these conditions. -/
structure MeasurementScale (B q D M k : ℕ) (α ε t ξ τ η K₀ : ℝ) : Prop where
  exponent : 1 ≤ 2*α
  precision : 0 < ε
  precision_small : ε < 1/4
  separation : 2 ≤ t
  columns : (B:ℝ) ≤ t^2
  centers : B+2*q+1 ≤ k
  pattern_pos : 0 < ξ
  pattern_small : ξ^2 ≤ 1
  circle_pos : 0 < τ
  circle_small : τ^2 ≤ 1
  near_pos : 0 ≤ η
  near_small : η ≤ 1
  copy_margin : η*(D:ℝ) ≤ 1/1000000
  column_margin : ξ+η ≤ 1/64
  level_size : 20000*t^2*(D:ℝ)^2 ≤ K₀
  level_flat : 512*t ≤ measurementWindowRadius α*K₀
  precision_margin : ε*(K₀*(M:ℝ)^2)*2^α ≤ α*t
  baseline_margin : 2*(2*α*3^(2*α-1))*η*Real.sqrt K₀*M ≤ t

theorem MeasurementScale.at_level {B q D M k : ℕ} [NeZero D] [NeZero M] {α ε t ξ τ η K₀ : ℝ}
    (h : MeasurementScale B q D M k α ε t ξ τ η K₀) (K : ℝ) (hl : K₀ ≤ K) (hu : K ≤ K₀*(M:ℝ)^2) :
    t ≤ K ∧ 4*t ≤ K₀ ∧ 0 ≤ measurementCap α K t ∧ measurementCap α K t ≤ 128*t*measurementSlope α K ∧
    (K+t)^α-(K-t)^α ≤ measurementCap α K t ∧ 2*t*measurementSlope α K ≤ (K+128*t)^α-(K+t)^α ∧
    measurementCap α K t+2*t*measurementSlope α K ≤ (K+500*t)^α-(K+128*t)^α ∧
    ε*(K+500*t)^α ≤ t*measurementSlope α K ∧
    (2*α*3^(2*α-1))*η ≤ t*measurementSlope α K := by
  have hα : 0 < α := by linarith [h.exponent]
  have ht : 0 < t := by linarith [h.separation]
  have hd : (1:ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hDD := one_le_pow₀ hd (n:=2)
  have hb := mul_le_mul_of_nonneg_left hDD (sq_nonneg t)
  have hsize : 500*t ≤ K₀ := by nlinarith only [h.level_size,h.separation,hb,sq_nonneg (t-1)]
  have hK₀ : 0 < K₀ := by linarith
  have hK := hK₀.trans_le hl
  obtain ⟨hr,_,hwindow⟩ := measurementWindowRadius_spec hα
  have hflat := h.level_flat.trans (mul_le_mul_of_nonneg_left hl hr.le)
  obtain ⟨hL₀,hL₁,hclip,hactive,hoff⟩ := measurementClipMargins hα hK ht hflat (hwindow K · · hK)
  have hs : 0 < measurementSlope α K := mul_pos hα (Real.rpow_pos_of_pos hK _)
  have hprec := h.precision_margin
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu h.precision.le) (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) α)
  have hp := measurement_discount_precision hα hK h.precision.le ht (hsize.trans hl) (he.trans hprec)
  have hm : (0:ℝ)< M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  let F := Real.sqrt K₀*M/t
  have hF : 0 < F := by dsimp [F]; positivity
  have hsq : K ≤ (t*F)^2 := by
    rw [show t*F= Real.sqrt K₀*M by dsimp [F]; field_simp, mul_pow,Real.sq_sqrt hK₀.le]
    exact hu
  have hmin := measurement_min_slope (by linarith [h.exponent] : 1/2 ≤ α) (by linarith [h.separation] : 1 ≤ K) ht hF hsq
  have hbase : (2*α*3^(2*α-1))*η ≤ 1/(2*F) := by
    apply (le_div_iff₀ (by positivity : 0<2*F)).2
    dsimp [F]
    field_simp
    nlinarith only [h.baseline_margin]
  exact ⟨by linarith,by linarith, (by positivity : 0 ≤ 32*t*measurementSlope α K).trans hL₀,
    hL₁,hclip,hactive,hoff,hp,hbase.trans hmin⟩
end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {A L : Type*} [Fintype A] [Nonempty A] [Fintype L]

/-- Equation (33), with the priced error denoted by E. -/
theorem far_contributions_total (ν U : A → ℝ) (n far cap E : ℝ)
    (hmass : ∑ a, ν a = n - far)
    (htest : ∀ a, cap * ν a + U a ≤ n * cap / Fintype.card A + E) :
    ∑ a, U a ≤ cap * far + (Fintype.card A : ℝ) * E := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : cap * (∑ a, ν a) + ∑ a, U a ≤ n * cap + (Fintype.card A : ℝ) * E := by
    calc
      cap * (∑ a, ν a) + ∑ a, U a = ∑ a, (cap * ν a + U a) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ _a : A, (n * cap / Fintype.card A + E) :=
        Finset.sum_le_sum (fun a _ => htest a)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hA]
        <;> ring
  rw [hmass] at hs
  linarith

/-- Summing the uniform recovery inequalities, before inserting the coefficient
bounds (27). This is the algebraic averaging step behind (34). -/
theorem average_measurement_bound (err ν : A → ℝ) (farTest : L → A → ℝ)
    (weight testCap testError : L → ℝ) (n far t base residual : ℝ)
    (hw : ∀ l, 0 ≤ weight l) (hres : 0 ≤ residual) (ht : 0 ≤ t)
    (hν : ∑ a, ν a ≤ n)
    (hfar : ∀ l, ∑ a, farTest l a ≤ testCap l * far + Fintype.card A * testError l)
    (herr : ∀ a, 2 * t * err a ≤ base + (∑ l, weight l * farTest l a) +
      residual * t * (ν a + n / Fintype.card A)) :
    average (fun a => 2 * t * err a) ≤ base +
      (∑ l, weight l * (testCap l * far + Fintype.card A * testError l)) /
        Fintype.card A + 2 * residual * t * n / Fintype.card A := by
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hAne : (Fintype.card A : ℝ) ≠ 0 := ne_of_gt hA
  have hfs : (∑ a, ∑ l, weight l * farTest l a) ≤
      ∑ l, weight l * (testCap l * far + Fintype.card A * testError l) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro l hl
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hfar l) (hw l)
  have hrs : (∑ a, residual * t * (ν a + n / Fintype.card A)) ≤
      2 * residual * t * n := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hn : (∑ _a : A, n / (Fintype.card A : ℝ)) = n := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hAne]
      <;> ring
    rw [hn]
    have hmul := mul_le_mul_of_nonneg_left hν (mul_nonneg hres ht)
    nlinarith
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset A)) => herr a)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold average
  apply (div_le_iff₀ hA).2
  have hsum : (∑ a, 2 * t * err a) ≤ (Fintype.card A : ℝ) * base +
      (∑ l, weight l * (testCap l * far + Fintype.card A * testError l)) +
      2 * residual * t * n := by linarith
  calc
    (∑ a, 2 * t * err a) ≤ _ := hsum
    _ = _ := by
      simp only [add_mul, div_mul_cancel₀ _ hAne]
      ring

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {X : Type*}

theorem paired_absolute_budget (P Q : WeightedPointSet X) (f g : X → ℝ) (E F : ℝ)
    (hf : |Q.sum f-P.sum f| ≤ E) (hg : |Q.sum g-P.sum g| ≤ F) :
    |Q.sum (fun x => f x-g x)-P.sum (fun x => f x-g x)| ≤ E+F := by
  rw [WeightedPointSet.sum_sub,WeightedPointSet.sum_sub]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hf).1,(abs_le.mp hg).2],
    by linarith [(abs_le.mp hf).2,(abs_le.mp hg).1]⟩

variable {B q D r s M k : ℕ} [NeZero B] [NeZero q] [NeZero D] [NeZero M]
/-- The paired and four-term bounds (32), with the unweighted input mass
and an explicit constant independent of the selected columns and directions. -/
theorem MeasurementScale.priced_tests {α ε t ξ τ η K₀ : ℝ}
    (H : MeasurementScale B q D M k α ε t ξ τ η K₀)
    (m : (Fin r → Bool) → ℕ) (K : ℝ) (hl : K₀ ≤ K) (hu : K ≤ K₀*(M:ℝ)^2)
    (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) (hθ : ∀ i, normSq (θ i)=1)
    (Q : WeightedPointSet (Euclidean (Fintype.card (RealizedGridAxis B q D r s))))
    (hc : IsCapacitatedCoreset (WeightedPointSet.ofFinset (gridInput s m t ξ τ)) Q k (2*α) ε)
    (hs : Q.supportSize < s) :
    let P := WeightedPointSet.ofFinset (gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ)
    let r₂ := 2+ξ^2+τ^2
    let U := fun y => gridU (fromCoordinates (V:=RealizedGridAxis B q D r s) y) a K t r₂ α
    let Δ := fun y => gridDelta (fromCoordinates (V:=RealizedGridAxis B q D r s) y) a K t r₂ α S θ
    let E := 16*4^α*ε*P.mass*(1+K^α/(2:ℝ)^D)
    |Q.sum U-P.sum U| ≤ E ∧ |Q.sum Δ-P.sum Δ| ≤ E := by
  intro P r₂ U Δ E
  let β := measurementPrice α r₂ K t
  let L := measurementCap α K t
  let f (mode : Option Bool) (l : ℝ) := fun y =>
    measuringValue mode (fromCoordinates (V:=RealizedGridAxis B q D r s) y) K t r₂ α β l a S θ
  let e := ε*P.mass*(r₂^α+3*(K+128*t)^α/(2:ℝ)^D)
  have hα : 0 < α := by linarith [H.exponent]
  obtain ⟨htK,_,hL,_,_,_,hgap,herr,_⟩ := H.at_level K hl hu
  have Hf (mode : Option Bool) (l : ℝ) (hl' : l≤ L) : |Q.sum (f mode l)-P.sum (f mode l)| ≤ e :=
    measurement_priced_input m t ξ τ η α ε K l mode a S θ hθ H.separation H.columns H.pattern_pos H.pattern_small
      H.circle_pos H.circle_small H.near_pos H.near_small H.copy_margin H.column_margin hα H.precision
      H.precision_small (H.level_size.trans hl) H.centers hL hl' herr hgap Q hc hs
  have hU : |Q.sum U-P.sum U| ≤ e+e := paired_absolute_budget P Q (f none 0) (f none L) _ _ (Hf _ _ hL) (Hf _ _ le_rfl)
  let g (l : ℝ) y := f (some false) l y-f (some true) l y
  have hG (l : ℝ) (hl' : l≤ L) : |Q.sum (g l)-P.sum (g l)| ≤ e+e :=
    paired_absolute_budget P Q _ _ e e (Hf _ _ hl') (Hf _ _ hl')
  have hΔ : Δ= fun y => g 0 y-g L y := by
    funext y
    dsimp only [Δ,gridDelta]
    rw [measuringDelta_four _ _ _ _ _ _ hL]
    change _ = (f (some false) 0 y-f (some true) 0 y)-(f (some false) L y-f (some true) L y)
    dsimp only [f,measuringValue]
    ring
  rw [hΔ]
  have hD := paired_absolute_budget P Q (g 0) (g L) _ _ (hG 0 hL) (hG L le_rfl)
  have hεn := mul_nonneg H.precision.le P.mass_nonneg
  have hR : r₂ ≤ 4 := by dsimp [r₂]; linarith [H.pattern_small,H.circle_small]
  have hR' := Real.rpow_le_rpow (by dsimp [r₂]; positivity : 0≤ r₂) hR hα.le
  have ht : 0 < t := by linarith [H.separation]
  have h1 : (1:ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hKK : 128*t ≤ K := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n:=2)) (sq_nonneg t)
    nlinarith only [h,H.level_size,hl,H.separation,sq_nonneg (t-1)]
  have hpow := Real.rpow_le_rpow (by linarith : 0 ≤ K+128*t) (by linarith : K+128*t ≤ 4*K) hα.le
  rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ K)] at hpow
  have htp := div_le_div_of_nonneg_right hpow (show (0:ℝ) ≤ (2:ℝ)^D by positivity)
  have htp' : 3*(K+128*t)^α/(2:ℝ)^D ≤ 3*(4:ℝ)^α*(K^α/(2:ℝ)^D) := by
    calc
      _ = 3*((K+128*t)^α/(2:ℝ)^D) := by ring
      _ ≤ 3*((4:ℝ)^α*K^α/(2:ℝ)^D) := mul_le_mul_of_nonneg_left htp (by norm_num)
      _ = _ := by ring
  have hn := mul_le_mul_of_nonneg_left (add_le_add hR' htp') hεn
  have hn' : 0 ≤ ε*P.mass*((4:ℝ)^α*(K^α/(2:ℝ)^D)) :=
    mul_nonneg hεn (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (div_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity)))
  have hn₀ := mul_nonneg hεn (Real.rpow_nonneg (by norm_num : (0:ℝ)≤4) α)
  have hkpt : 0 ≤ K+128*t := by linarith
  have he₀ : 0 ≤ e := mul_nonneg hεn (add_nonneg (Real.rpow_nonneg (by dsimp [r₂]; positivity) _)
    (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hkpt α)) (by positivity)))
  have hE : (e+e)+(e+e) ≤ E := by dsimp only [E,e]; nlinarith only [hn,hn',hn₀]
  exact ⟨hU.trans (by linarith only [hE,he₀]),hD.trans hE⟩

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s M k : ℕ} [NeZero B] [NeZero q] [NeZero D] [NeZero M]
abbrev GridEuclidean (B q D r s : ℕ) := Euclidean (Fintype.card (RealizedGridAxis B q D r s))
def readU (a : Fin D → Bool) (K t r₂ α : ℝ) (y : GridEuclidean B q D r s) :=
  gridU (fromCoordinates (V:=RealizedGridAxis B q D r s) y) a K t r₂ α
def readDelta (a : Fin D → Bool) (K t r₂ α : ℝ) (S : Fin q → Finset (Fin B))
    (θ : Fin q → Fin (r+1) → ℝ) (y : GridEuclidean B q D r s) :=
  gridDelta (fromCoordinates (V:=RealizedGridAxis B q D r s) y) a K t r₂ α S θ
def readShift (a : Fin D → Bool) (t r₂ : ℝ) (S : Fin q → Finset (Fin B))
    (i : Fin q) (y : GridEuclidean B q D r s) :=
  measurementOffsetRow (fromCoordinates (V:=RealizedGridAxis B q D r s) y) a (S i) i t r₂
def readProjection (t : ℝ) (θ : Fin q → Fin (r+1) → ℝ) (i : Fin q) (y : GridEuclidean B q D r s) :=
  2*t*absProjection (measurementEmbedding B q D r s (θ i)) y

theorem readProjection_eq (t : ℝ) (θ : Fin q → Fin (r+1) → ℝ) (i : Fin q) (y : GridEuclidean B q D r s) :
    readProjection (B:=B) (D:=D) (s:=s) t θ i y = measurementReduction (fromCoordinates y) (θ i) t := by
  change 2*t*|dot (toCoordinates (measurementPattern (B:=B) (q:=q) (D:=D) (s:=s) (θ i))) y|=_
  rw [dot_toCoordinates_left,dot_comm]
  rfl

theorem MeasurementScale.read_group {α ε t ξ τ η K₀ : ℝ}
    (H : MeasurementScale B q D M k α ε t ξ τ η K₀)
    (m : (Fin r → Bool) → ℕ) (K : ℝ) (hl : K₀ ≤ K) (hu : K ≤ K₀*(M:ℝ)^2)
    (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) (hθ : ∀ i, normSq (θ i)=1)
    (g : GridGroup B q D) (y : GridEuclidean B q D r s)
    (hy : y ∈ pointNeighborhood (gridGroupPoints s m t ξ τ g) η) :
    let r₂ := 2+ξ^2+τ^2
    let h := readShift a t r₂ S g.2.1 y
    let u := readProjection t θ g.2.1 y
    readU a K t r₂ α y=(if g.1= a then measurementCap α K t else 0) ∧
      readDelta a K t r₂ α S θ y=(if g.1= a ∧ g.2.2 ∈ S g.2.1 then (K+h)^α-(K+h-u)^α else 0) ∧
      (g.1= a → g.2.2 ∈ S g.2.1 → (0 ≤ u ∧ u ≤ 2*t) ∧ |h| ≤ K₀/4 ∧ |h-u| ≤ K₀/4) := by
  intro r₂ h u
  obtain ⟨p,hp,hyp⟩ := hy
  obtain ⟨v,_,rfl⟩ := mem_image.mp hp
  let y' := fromCoordinates (V:=RealizedGridAxis B q D r s) y
  have hyy : toCoordinates y'= y := toCoordinates_fromCoordinates y
  have hh : euclideanDistance (toCoordinates y') (toCoordinates (gridSite t ξ τ g v)) ≤ η := hyy.symm ▸ hyp
  obtain ⟨htK,ht₀K,hL,_,hcap,ha,ho,_,hb⟩ := H.at_level K hl hu
  have hα : 0 < α := by linarith [H.exponent]
  have hbase := measurementNear_baseline g v y' t ξ τ η hh
  have hb' := measurement_baseline_stability H.exponent
    (show 0 ≤ r₂ by dsimp [r₂]; positivity) (show r₂ ≤ 4 by dsimp [r₂]; linarith [H.circle_small,H.pattern_small])
    (nearestDistance_nonneg _ _) H.near_small hbase
  obtain ⟨h₁,h₂,h₃⟩ := measurement_read_near g v y' a S θ t ξ τ η α K H.separation H.columns
    H.pattern_pos.le H.pattern_small H.circle_small H.near_small H.copy_margin H.column_margin hθ hh hα
    htK hL hcap ha ho (hb'.trans hb)
  have hu' : u = measurementReduction y' (θ g.2.1) t := readProjection_eq _ _ _ _
  rw [hu']
  refine ⟨h₁,h₂,?_⟩
  intro hg hs
  obtain ⟨ht₁,ht₂,hu₁,hu₂⟩ := h₃ hg hs
  exact ⟨⟨hu₁,hu₂⟩,ht₁.trans (by linarith),ht₂.trans (by linarith)⟩

theorem MeasurementScale.all_points {α ε t ξ τ η K₀ : ℝ}
    (H : MeasurementScale B q D M k α ε t ξ τ η K₀) (K : ℝ) (hl : K₀ ≤ K) (hu : K ≤ K₀*(M:ℝ)^2)
    (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ) (hθ : ∀ i, normSq (θ i)=1)
    (y : GridEuclidean B q D r s) :
    let r₂ := 2+ξ^2+τ^2
    0 ≤ readU a K t r₂ α y ∧ readU a K t r₂ α y ≤ measurementCap α K t ∧
    0 ≤ readDelta a K t r₂ α S θ y ∧ readDelta a K t r₂ α S θ y ≤ readU a K t r₂ α y := by
  intro r₂
  have hh := H.at_level K hl hu
  have hα : 0 ≤ α := by linarith [H.exponent]
  have ht : 0 ≤ t := by linarith [H.separation]
  let y' := fromCoordinates (V:=RealizedGridAxis B q D r s) y
  apply gridUDelta_bounds y' a K t r₂ α S θ ht hα hh.2.2.1
  intro i
  have hsq b := measuringSquare_nonneg (some true) y' K t r₂ a S θ (.inr (.inr (i,b)))
    (measuringIndex_height _ _ _ r₂ a S θ hθ H.separation H.columns
      (by dsimp [r₂]; linarith [H.circle_small,H.pattern_small]) (H.level_size.trans hl) _)
  rw [← measuringSquare_pair y' K t r₂ ht a S θ i]
  exact le_min (hsq true) (hsq false)

theorem gridGeometry_copy_mass [NeZero D] (m : (Fin r → Bool) → ℕ) (t ξ τ η : ℝ)
    (ht : 2 ≤ t) (hξ : 0 < ξ) (hτ : 0 < τ) (hη : 0 < η) (hsep : (2*η)^2 < min 2 (4/(D:ℝ)))
    (a : Fin D → Bool) :
    let G := gridGeometry (B:=B) (q:=q) s m t ξ τ η ht hη hsep
    let P := WeightedPointSet.ofFinset G.input
    G.nearMass P a= P.mass/(2:ℝ)^D := by
  intro G P
  have hw (i : Fin q) (j : Fin B) : (G.nearMeasure P a i j).mass = (2*∑ x, m x:ℕ) := by
    have h := G.inputNear_sum a i j (fun _ => 1)
    change (G.nearMeasure P a i j).mass = (WeightedPointSet.ofFinset _).mass at h
    rw [WeightedPointSet.ofFinset_mass] at h
    exact h.trans (by exact_mod_cast gridGroupPoints_card s m t ξ τ hξ hτ (a,i,j))
  have hn : P.mass = (gridIndexCount B q D r m : ℝ) := (WeightedPointSet.ofFinset_mass _).trans
    (by exact_mod_cast gridInput_card (B:=B) (q:=q) (D:=D) s m t ξ τ ht hξ hτ)
  rw [GroupGeometry.nearMass,hn,gridIndexCount_eq]
  simp only [hw,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp <;> ring

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq J]
variable {d r : ℕ}
theorem GroupGeometry.single_copy_test (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d))
    (a : A) (L : ℝ) (U : Euclidean d → ℝ)
    (hnear : ∀ a' i j x, x ∈ (G.nearMeasure Q a' i j).support → U x= if a'= a then L else 0) :
    Q.sum U=(G.farMeasure Q).sum U+L*G.nearMass Q a := by
  have hs (a' : A) (i : I) (j : J) : (G.nearMeasure Q a' i j).sum U =
      if a'= a then L*(G.nearMeasure Q a' i j).mass else 0 := by
    rw [weighted_sum_congr _ (hnear a' i j),WeightedPointSet.sum_const]
    by_cases ha : a'= a <;> simp [ha,mul_comm]
  rw [G.measure_partition Q U]
  simp [hs,GroupGeometry.nearMass,sum_ite_irrel,mul_sum]

theorem GroupGeometry.selectedMoment_difference (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d))
    (a : A) (S : I → Finset J) (θ : I → Euclidean d) (t : ℝ) :
    let u := fun i y => 2*t*absProjection (θ i) y
    G.selectedMoment Q a S u-G.selectedMoment (WeightedPointSet.ofFinset G.input) a S u =
      2*t*(∑ i, ∑ j ∈ S i, G.projectionError Q a i j (θ i)) := by
  intro u
  unfold selectedMoment
  simp_rw [u,WeightedPointSet.sum_const_mul,G.inputNear_sum,GroupGeometry.projectionError,
    Finset.mul_sum,← Finset.sum_sub_distrib,mul_sub]

variable {B q D r s M k : ℕ} [NeZero B] [NeZero q] [NeZero D] [NeZero M]
theorem MeasurementScale.far_test_total {α ε t ξ τ η K₀ : ℝ}
    (H : MeasurementScale B q D M k α ε t ξ τ η K₀) (m : (Fin r → Bool) → ℕ)
    (hη : 0<η) (hsep : (2*η)^2< min 2 (4/(D:ℝ))) (K : ℝ) (hl : K₀≤ K) (hu : K≤ K₀*(M:ℝ)^2)
    (Q : WeightedPointSet (GridEuclidean B q D r s))
    (hc : IsCapacitatedCoreset (WeightedPointSet.ofFinset (gridInput s m t ξ τ)) Q k (2*α) ε)
    (hs : Q.supportSize < s) :
    let G := gridGeometry (B:=B) (q:=q) s m t ξ τ η H.separation hη hsep
    let P := WeightedPointSet.ofFinset G.input
    let r₂ := 2+ξ^2+τ^2
    let L := measurementCap α K t
    let A := (2:ℝ)^D
    let E := 16*4^α*ε*P.mass*(1+K^α/A)
    (∑ a, (G.farMeasure Q).sum (readU a K t r₂ α)) ≤ L*(G.farMeasure Q).mass+A*E := by
  classical
  intro G P r₂ L A E
  let θ := fun _ : Fin q => spike (0:Fin (r+1)) 1
  let S := fun _ : Fin q => (∅ : Finset (Fin B))
  have hθ i : normSq (θ i)=1 := by simp [θ,normSq,spike_norm_sq]
  have hcard : (Fintype.card (Fin D → Bool):ℝ)= A := by simp [A]
  have hmass : Q.mass= P.mass := hc.1
  have hid (T : WeightedPointSet _) (a : Fin D → Bool) :
      T.sum (readU a K t r₂ α)=(G.farMeasure T).sum (readU a K t r₂ α)+L*G.nearMass T a := by
    apply G.single_copy_test
    intro a' i j y hy
    exact (H.read_group m K hl hu a S θ hθ (a',i,j) y ((mem_filter.mp hy).2)).1
  have htest (a : Fin D → Bool) :
      L*G.nearMass Q a + (G.farMeasure Q).sum (readU a K t r₂ α) ≤ P.mass*L/Fintype.card (Fin D → Bool)+E := by
    have h := (abs_le.mp (H.priced_tests m K hl hu a S θ hθ Q hc hs).1).2
    change Q.sum (readU a K t r₂ α)-P.sum (readU a K t r₂ α) ≤ E at h
    rw [hid Q,hid P,G.inputFar_sum,zero_add,
      gridGeometry_copy_mass m t ξ τ η H.separation H.pattern_pos H.circle_pos hη hsep a] at h
    rw [hcard]
    dsimp only [A] at *
    linarith only [show P.mass*L/(2:ℝ)^D= L*(P.mass/(2:ℝ)^D) by ring,h]
  have hh := far_contributions_total (G.nearMass Q) (fun a => (G.farMeasure Q).sum (readU a K t r₂ α))
    P.mass (G.farMeasure Q).mass L E (by rw [← hmass]; exact G.mass_partition Q) htest
  simpa only [hcard] using hh

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real
/-- Inserting (27) in the averaged cap charge (33) gives (34), before
substitution of the localization bound. -/
theorem measurement_average_coefficients {K₀ α C n ε t A far : ℝ} {M : ℕ}
    (cert : InterpolationCertificate α K₀ C M) (hK : 0 < K₀) (hα : 0 < α)
    (ht : 0 ≤ t) (hn : 0 ≤ n) (he : 0 ≤ ε) (hA : K₀^α ≤ A) (hfar : 0 ≤ far)
    (hc : ∀ j, measurementCap α (cert.level j) t ≤ 128*t*measurementSlope α (cert.level j)) :
    let W := fun j => |cert.coefficient j|
    let E := fun j => 16*4^α*ε*n*(1+cert.level j^α/A)
    let L := fun j => measurementCap α (cert.level j) t
    (∑ j, W j*E j)+(∑ j, W j*(L j*far+A*E j))/A+
        2*(2*C*2^(-(M:ℝ)))*t*n/A ≤
      (64*4^α*C)*ε*n*K₀^(1-α)*M^2+(128*α*C)*t*M*far/A+
        (4*C)*2^(-(M:ℝ))*t*n/A := by
  intro W E L
  have hA₀ := (Real.rpow_pos_of_pos hK α).trans_le hA
  obtain ⟨he₁,hc₁⟩ := measurement_coefficient_sums hK hA hα ht cert hc
  let b := 16*4^α*ε*n
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbase : (∑ j, W j*E j) ≤ b*(2*C*K₀^(1-α)*(M:ℝ)^2) := by
    have heq (j : Fin M) : W j*E j= b*(W j*(1+cert.level j^α/A)) := by dsimp [E,b]; ring
    simp_rw [heq]; rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left he₁ hb
  have hsplit : (∑ j, W j*(L j*far+A*E j))/A =
      (∑ j, W j*L j)*far/A+(∑ j, W j*E j) := by
    have heq j : W j*(L j*far+A*E j)=(W j*L j)*far+A*(W j*E j) := by ring
    simp_rw [heq]; rw [sum_add_distrib,← sum_mul,← mul_sum]
    field_simp
  rw [hsplit]
  have hcap := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁ hfar) hA₀.le
  change (∑ j, W j*L j)*far/A ≤ _ at hcap
  dsimp only [b] at hbase
  calc
    _ ≤ (16*4^α*ε*n*(2*C*K₀^(1-α)*(M:ℝ)^2))+
        ((128*α*C*t*M*far/A)+(16*4^α*ε*n*(2*C*K₀^(1-α)*(M:ℝ)^2)))+
        2*(2*C*2^(-(M:ℝ)))*t*n/A := add_le_add (add_le_add hbase (add_le_add hcap hbase)) le_rfl
    _ = _ := by push_cast; ring

/-- Ceiling choice of the number of interpolation levels. -/
theorem select_measurement_levels (L ε : ℝ) (hL : 1 ≤ L) (he : 0 < ε) (heL : 1/ε ≤ exp L) :
    let c := 1/log 2+1
    let M := ⌈c*L⌉₊
    1 ≤ M ∧ (M:ℝ) ≤ (c+1)*L ∧ (2:ℝ)^(-(M:ℝ)) ≤ ε := by
  intro c M
  have hp := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hc : 1 ≤ c := by dsimp [c]; linarith [one_div_pos.mpr hp]
  have hM₀ := Nat.le_ceil (c*L)
  change c*L ≤ (M:ℝ) at hM₀
  have hML : 1 ≤ c*L := one_le_mul_of_one_le_of_one_le hc hL
  have hMr := hML.trans hM₀
  have hM : 1 ≤ M := by exact_mod_cast hMr
  refine ⟨hM,?_,?_⟩
  · have h := Nat.ceil_lt_add_one (zero_le_one.trans hML)
    change (M:ℝ) < c*L+1 at h
    nlinarith
  · have hlog : L/log 2 ≤ M := by
      apply le_trans _ hM₀
      rw [show c*L= L/log 2+L by dsimp [c]; ring]
      linarith
    have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hp).mp hlog)
    have h := heL.trans hexp
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at h
    rw [Real.rpow_neg (by norm_num),Real.rpow_natCast]
    apply (inv_le_comm₀ (by positivity) he).2
    simpa only [one_div] using h

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real
/-- The lower bound on K0^alpha used to absorb the coefficient mass.
In this estimate only one power of D is needed. -/
theorem measurement_level_lower {t D K₀ C₀ α : ℝ} (ht : 0 < t) (hD : 1 ≤ D)
    (hC : 1 ≤ C₀) (hα : 1 ≤ 2*α) (hK : K₀= C₀*t^2*D^2) :
    t^(2*α)*D ≤ K₀^α := by
  have hd := zero_lt_one.trans_le hD
  have hα₀ : 0 ≤ α := by linarith
  have hbase : (t*D)^2 ≤ K₀ := by
    rw [hK,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg t) (sq_nonneg D))]
  have hh := Real.rpow_le_rpow (sq_nonneg _) hbase hα₀
  have hpow : ((t*D)^2)^α= t^(2*α)*D^(2*α) := by
    rw [← Real.rpow_natCast (t*D) 2,← Real.rpow_mul (mul_nonneg ht.le hd.le)]
    norm_num only [Nat.cast_ofNat]
    rw [Real.mul_rpow ht.le hd.le]
  rw [hpow] at hh
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD hα

def measurementRateConstant (α C C₀ Cfar U κ : ℝ) :=
  64*4^α*C*C₀*U^3+128*α*C*Cfar/κ^2*U^9+4*C

/-- Substituting (29) in (34) and absorbing all three terms into the
logarithmic degree ten in Lemma 10.3. -/
theorem measurement_rate_absorb {z : ℕ} {C C₀ Cfar U κ t L n ε A K₀ D d M far η : ℝ}
    (hz : 1 ≤ z) (hC : 0 ≤ C) (hc₀ : 1 ≤ C₀) (hcf : 0 ≤ Cfar) (hU : 0 < U) (hκ : 0 < κ)
    (ht : 2 ≤ t) (hL : 1 ≤ L) (hn : 0 ≤ n) (he : 0 ≤ ε)
    (hD : 1 ≤ D) (hd : 0 < d) (hM : 0 < M)
    (hDl : D ≤ U*L) (hdl : d ≤ U*L) (hMl : M ≤ U*L)
    (hK : K₀= C₀*t^2*D^2) (hA : K₀^((z:ℝ)/2) ≤ A) (hη : η=κ/(D*M*d^2))
    (hfar : far ≤ Cfar*ε*n*t*D/η^2) (hres : (2:ℝ)^(-M) ≤ ε) :
    let α := (z:ℝ)/2
    (64*4^α*C)*ε*n*K₀^(1-α)*M^2 + (128*α*C)*t*M*far/A+
        (4*C)*2^(-M)*t*n/A ≤
      measurementRateConstant α C C₀ Cfar U κ * ε*n*t^(2-(z:ℝ))*L^10 := by
  intro α
  have ht₀ : 0 < t := by linarith
  have hD₀ := zero_lt_one.trans_le hD
  have hc₁ := zero_lt_one.trans_le hc₀
  have hK₀ : 0 < K₀ := by rw [hK]; positivity
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hz' : 1 ≤ (z:ℝ) := by exact_mod_cast hz
  have htwo : 2*α=(z:ℝ) := by dsimp [α]; ring
  have hpow := measurement_level_lower ht₀ hD hc₀ (htwo ▸ hz' : 1 ≤ 2*α) hK
  rw [htwo] at hpow
  have hA' := hpow.trans hA
  have hdz : 0 < t^(z:ℝ)*D := mul_pos (Real.rpow_pos_of_pos ht₀ _) hD₀
  have hA₀ := hdz.trans_le hA'
  have hscale : t^(2-(z:ℝ))= t^2/t^(z:ℝ) := by rw [Real.rpow_sub ht₀,Real.rpow_two]
  have hKpow : K₀^(1-α) ≤ C₀*t^(2-(z:ℝ))*D := by
    rw [Real.rpow_sub hK₀,Real.rpow_one]
    calc
      K₀/K₀^α ≤ K₀/(t^(z:ℝ)*D) := div_le_div_of_nonneg_left hK₀.le hdz hpow
      _ = _ := by rw [hK,hscale]; field_simp
  have hDML : D*M^2 ≤ U^3*L^10 := by
    have hh : D*M^2 ≤ (U*L)^3 := by calc
      _ ≤ (U*L)*(U*L)^2 := by gcongr
      _ = _ := by ring
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 3 ≤ 10)) (by positivity))
  have hDML' : D^2*M^3*d^4 ≤ U^9*L^10 := by
    have hh : D^2*M^3*d^4 ≤ (U*L)^9 := by calc
      _ ≤ (U*L)^2*(U*L)^3*(U*L)^4 := by gcongr
      _ = _ := by ring
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 9 ≤ 10)) (by positivity))
  have hfirst : K₀^(1-α)*M^2 ≤ C₀*t^(2-(z:ℝ))*(U^3*L^10) := by
    calc
      _ ≤ (C₀*t^(2-(z:ℝ))*D)*M^2 := mul_le_mul_of_nonneg_right hKpow (sq_nonneg _)
      _ = C₀*t^(2-(z:ℝ))*(D*M^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDML (by positivity)
  have hsec : t*M*far/A ≤ Cfar*ε*n*t^(2-(z:ℝ))/κ^2*(U^9*L^10) := by
    calc
      _ ≤ t*M*(Cfar*ε*n*t*D/η^2)/A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfar (by positivity)) hA₀.le
      _ ≤ t*M*(Cfar*ε*n*t*D/η^2)/(t^(z:ℝ)*D) :=
        div_le_div_of_nonneg_left (by positivity) hdz hA'
      _ = Cfar*ε*n*t^(2-(z:ℝ))/κ^2*(D^2*M^3*d^4) := by
        rw [hη,hscale]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hDML' (by positivity)
  have hres' : 2^(-M)*t*n/A ≤ ε*n*t^(2-(z:ℝ))*L^10 := by
    have hA'' : t^(z:ℝ) ≤ A := (le_mul_of_one_le_right (Real.rpow_nonneg ht₀.le _) hD).trans hA'
    calc
      _ ≤ ε*t*n/A := by gcongr
      _ ≤ ε*t*n/t^(z:ℝ) := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ht₀ _) hA''
      _ ≤ ε*n*t^(2-(z:ℝ)) := by
        rw [hscale]
        apply (div_le_iff₀ (Real.rpow_pos_of_pos ht₀ _)).2
        field_simp
        nlinarith only [mul_nonneg (mul_nonneg he hn) (show 0≤ t-1 by linarith)]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  have h1 := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 64*4^α*C*ε*n by positivity)
  have h2 := mul_le_mul_of_nonneg_left hsec (show 0 ≤ 128*α*C by positivity)
  have h3 := mul_le_mul_of_nonneg_left hres' (show 0 ≤ 4*C by positivity)
  unfold measurementRateConstant
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  nlinarith only [h1,h2,h3]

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

end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Filter Real
open scoped Topology

/-- Minimal copy dimension in (23), with uniform logarithmic upper bound. -/
theorem select_copy_dimension (z : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t L : ℝ, 2 ≤ t → 1 ≤ L → t ≤ exp L →
      ∃ D : ℕ, 1 ≤ D ∧ C*(t*D)^z ≤ (2:ℝ)^D ∧
        (∀ i : ℕ, 1 ≤ i → i < D → (2:ℝ)^i < C*(t*i)^z) ∧
        (D:ℝ) ≤ K*L ∧ (2:ℝ)^D ≤ 2*C*(t*D)^z := by
  let b := sqrt 2
  have hb : 1 < b := by dsimp [b]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have hb₀ := zero_lt_one.trans hb
  have hl := Real.log_pos hb
  have hC' : 0 < C := by linarith
  have hev := (tendsto_pow_const_div_const_pow_of_one_lt z hb).eventually_lt_const
    (show (0:ℝ) < 1/C by positivity)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hev
  let K := (n₀:ℝ) + z/log b + 3
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro t L ht hL htL
  let a := (z:ℝ)*L/log b
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let j := n₀+⌈a⌉₊+1
  have hj : n₀ ≤ j := by dsimp [j]; omega
  have hja : a ≤ (j:ℝ) := by
    apply (Nat.le_ceil a).trans
    exact_mod_cast (show ⌈a⌉₊ ≤ j by dsimp [j]; omega)
  have hjL : (j:ℝ) ≤ K*L := by
    have hc := Nat.ceil_lt_add_one ha
    have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n₀) (sub_nonneg.mpr hL)
    dsimp only [j,K,a] at *
    push_cast
    rw [show ((n₀:ℝ)+z/log b+3)*L = n₀*L+(z:ℝ)*L/log b+3*L by ring]
    linarith only [hc,h₁,hL]
  have ht₀ : 0 ≤ t := by linarith
  have hpart : t^z ≤ b^j := by
    calc
      _ ≤ (exp L)^z := pow_le_pow_left₀ ht₀ htL z
      _ = exp ((z:ℝ)*L) := (exp_nat_mul L z).symm
      _ ≤ exp ((j:ℝ)*log b) := exp_le_exp.mpr ((div_le_iff₀ hl).mp hja)
      _ = _ := by rw [exp_nat_mul,exp_log hb₀]
  have hpart' : C*(j:ℝ)^z ≤ b^j := by
    have h := (div_lt_iff₀ (pow_pos hb₀ j)).mp (hn₀ j hj)
    field_simp at h
    linarith
  let P (n:ℕ) := 1 ≤ n ∧ C*(t*n)^z ≤ (2:ℝ)^n
  have hbj : b^j*b^j = (2:ℝ)^j := by
    rw [← mul_pow,← sq,show b^2=2 from Real.sq_sqrt (by norm_num)]
  have hgood : P j := by
    refine ⟨by dsimp [j]; omega,?_⟩
    calc
      _ = (C*(j:ℝ)^z)*t^z := by rw [mul_pow]; ring
      _ ≤ b^j*b^j := mul_le_mul hpart' hpart (by positivity) (by positivity)
      _ = _ := hbj
  have he : ∃ n, P n := ⟨j,hgood⟩
  let D := Nat.find he
  have hd := Nat.find_spec he
  change 1 ≤ D ∧ C*(t*D)^z ≤ (2:ℝ)^D at hd
  have hmin (i : ℕ) (hi : 1 ≤ i) (hiD : i< D) : (2:ℝ)^i < C*(t*i)^z := by
    exact lt_of_not_ge fun h => Nat.find_min he hiD ⟨hi,h⟩
  have hDj : D ≤ j := Nat.find_min' he hgood
  refine ⟨D,hd.1,hd.2,hmin,(by exact_mod_cast hDj : (D:ℝ) ≤ j) |>.trans hjL,?_⟩
  have hD₀ : (1:ℝ) ≤ D := by exact_mod_cast hd.1
  by_cases h : D = 1
  · rw [h]; simp only [pow_one,Nat.cast_one,mul_one]
    nlinarith [mul_le_mul hC (one_le_pow₀ (by linarith : 1 ≤ t) (n:=z)) zero_le_one hC'.le]
  · have hp : 1 ≤ D-1 := by omega
    have hpred := hmin (D-1) hp (by omega)
    have hmono := pow_le_pow_left₀ (mul_nonneg ht₀ (Nat.cast_nonneg (D-1)))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le D 1 : ((D-1:ℕ):ℝ) ≤ D) ht₀) z
    have hlast : (2:ℝ)^D = 2^(D-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hd.1]
    rw [hlast]; nlinarith only [hpred,mul_le_mul_of_nonneg_left hmono hC'.le]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real
/-- Largest admissible antipodal cube with even ambient dimension in (23).
Consecutive admissible cardinalities differ by a factor of four. -/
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
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {B q D r s M k : ℕ} [NeZero B] [NeZero q] [NeZero D] [NeZero M]

/-- The per-copy inequality immediately before averaging in Section 10.5.
Its entire right hand side is independent of the selected sets and directions. -/
theorem MeasurementScale.copy_error {α ε t ξ τ η K₀ C : ℝ}
    (H : MeasurementScale B q D M k α ε t ξ τ η K₀) (m : (Fin r → Bool) → ℕ)
    (hη : 0 < η) (hsep : (2*η)^2 < min 2 (4/(D:ℝ))) (cert : InterpolationCertificate α K₀ C M) (hC : 0 ≤ C)
    (Q : WeightedPointSet (GridEuclidean B q D r s))
    (hc : IsCapacitatedCoreset (WeightedPointSet.ofFinset (gridInput s m t ξ τ)) Q k (2*α) ε)
    (hs : Q.supportSize < s) (a : Fin D → Bool) (S : Fin q → Finset (Fin B)) (θ : Fin q → Fin (r+1) → ℝ)
    (hθ : ∀ i, normSq (θ i)=1) :
    let G := gridGeometry (B:=B) (q:=q) s m t ξ τ η H.separation hη hsep
    let P := WeightedPointSet.ofFinset G.input
    let r₂ := 2+ξ^2+τ^2
    let U := fun l => readU a (cert.level l) t r₂ α
    let E := fun l => 16*4^α*ε*P.mass*(1+cert.level l^α/(2:ℝ)^D)
    2*t*|∑ i, ∑ j ∈ S i, G.projectionError Q a i j (measurementEmbedding B q D r s (θ i))| ≤
      (∑ l, |cert.coefficient l| *E l)+(∑ l, |cert.coefficient l| *(G.farMeasure Q).sum (U l))+
        (2*C*2^(-(M:ℝ)))*t*(G.nearMass Q a+P.mass/(2:ℝ)^D) := by
  classical
  intro G P r₂ U E
  let u := @readProjection B q D r s t θ
  let h := @readShift B q D r s a t r₂ S
  let Δ (l : Fin M) := readDelta (s:=s) a (cert.level l) t r₂ α S θ
  let f := levelCombination cert.coefficient Δ
  have ht : 0 ≤ t := by linarith [H.separation]
  have hread (T : WeightedPointSet _) (a' : Fin D → Bool) i j y
      (hy : y ∈ (G.nearMeasure T a' i j).support) (l : Fin M) :=
    H.read_group m _ (cert.level_lower l) (cert.level_upper l) a S θ hθ (a',i,j) y ((mem_filter.mp hy).2)
  have hrec (T : WeightedPointSet _) :
      |T.sum f-G.selectedMoment T a S u| ≤ (∑ l, |cert.coefficient l| *(G.farMeasure T).sum (U l))+
        C*2^(-(M:ℝ))*(2*t)*G.nearMass T a := by
    apply G.near_combination_error T a S cert u h Δ U ht hC
    · intro l x _
      exact (H.all_points _ (cert.level_lower l) (cert.level_upper l) a S θ hθ x).2.2
    · intro a' i j x hx l
      exact (hread T a' i j x hx l).2.1
    · intro i j hj x hx
      exact (hread T a i j x hx 0).2.2 rfl hj
  have hp : |P.sum f-G.selectedMoment P a S u| ≤ C*2^(-(M:ℝ))*(2*t)*(P.mass/(2:ℝ)^D) := by
    have h' := hrec P
    dsimp only [P] at h'
    simp only [G.inputFar_sum,mul_zero,sum_const_zero,zero_add] at h'
    rw [gridGeometry_copy_mass m t ξ τ η H.separation H.pattern_pos H.circle_pos hη hsep a] at h'
    exact h'
  have hq := hrec Q
  have hc' : |Q.sum f-P.sum f| ≤ ∑ l, |cert.coefficient l| *E l := by
    exact levelCombination_comparison P Q _ _ _ fun l => (H.priced_tests m _ (cert.level_lower l)
      (cert.level_upper l) a S θ hθ Q hc hs).2
  have hdiff := G.selectedMoment_difference Q a S (fun i => measurementEmbedding B q D r s (θ i)) t
  change G.selectedMoment Q a S u-G.selectedMoment P a S u=2*t*_ at hdiff
  rw [← abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) ht),← abs_mul,← hdiff]
  have hlin (x y x' y' : ℝ) : |x-y| ≤ |x'-y'|+|x'-x|+|y'-y| := by
    rw [show x-y=(x'-y')-(x'-x)+(y'-y) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have htot := (hlin (G.selectedMoment Q a S u) (G.selectedMoment P a S u) (Q.sum f) (P.sum f)).trans
    (add_le_add (add_le_add hc' hq) hp)
  apply htot.trans
  ring_nf
  rfl

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
theorem good_copies_of_mean {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (R : ℝ)
    (hf : ∀ a, 0 ≤ f a) (hm : average f ≤ R) :
    ∃ good : Finset A, (9/10:ℝ)*Fintype.card A ≤ (good.card:ℝ) ∧
      ∀ a ∈ good, f a ≤ 10*R := by
  classical
  have hA : (0:ℝ)< Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ a, f a) ≤ (Fintype.card A:ℝ)*R := by
    rw [mul_comm]; exact (div_le_iff₀ hA).mp hm
  by_cases hR : 0< R
  · refine ⟨univ.filter (fun a => f a≤10*R),?_,fun a ha => (mem_filter.mp ha).2⟩
    have h := nine_tenths_small f R hf hR hsum
    linarith
  · have h₀ : 0 ≤ average f := div_nonneg (sum_nonneg fun a _ => hf a) hA.le
    have hR' : R=0 := le_antisymm (le_of_not_gt hR) (h₀.trans hm)
    subst R
    refine ⟨univ,by simp only [card_univ]; linarith,?_⟩
    intro a _
    have hh := single_le_sum (fun i (_ : i ∈ univ) => hf i) (mem_univ a)
    linarith

variable {B q D r s M k : ℕ} [NeZero B] [NeZero q] [NeZero D] [NeZero M]
theorem MeasurementScale.good_copies {α ε t ξ τ η K₀ C : ℝ}
    (H : MeasurementScale B q D M k α ε t ξ τ η K₀) (m : (Fin r → Bool) → ℕ)
    (hη : 0<η) (hsep : (2*η)^2< min 2 (4/(D:ℝ))) (cert : InterpolationCertificate α K₀ C M) (hC : 0 ≤ C)
    (hA : K₀^α ≤ (2:ℝ)^D)
    (Q : WeightedPointSet (GridEuclidean B q D r s))
    (hc : IsCapacitatedCoreset (WeightedPointSet.ofFinset (gridInput s m t ξ τ)) Q k (2*α) ε)
    (hs : Q.supportSize < s) :
    let G := gridGeometry (B:=B) (q:=q) s m t ξ τ η H.separation hη hsep
    let P := WeightedPointSet.ofFinset G.input
    let A := (2:ℝ)^D
    let far := (G.farMeasure Q).mass
    let R := (64*4^α*C)*ε*P.mass*K₀^(1-α)*(M:ℝ)^2+(128*α*C)*t*M*far/A+
      (4*C)*2^(-(M:ℝ))*t*P.mass/A
    ∃ good : Finset (Fin D → Bool), (9/10:ℝ)*Fintype.card (Fin D → Bool) ≤ (good.card:ℝ) ∧
      ∀ a ∈ good, ∀ θ : Fin q → Euclidean (r+1), (∀ i, normSq (θ i)=1) → ∀ S : Fin q → Finset (Fin B),
        2*t*|∑ i, ∑ j ∈ S i, G.projectionError Q a i j (measurementEmbedding B q D r s (θ i))| ≤ 10*R := by
  intro G P A far R
  let r₂ := 2+ξ^2+τ^2
  let W (l : Fin M) := |cert.coefficient l|
  let cap l := measurementCap α (cert.level l) t
  let E l := 16*4^α*ε*P.mass*(1+cert.level l^α/A)
  let base := ∑ l, W l*E l
  let U (l : Fin M) (a : Fin D → Bool) := (G.farMeasure Q).sum (readU a (cert.level l) t r₂ α)
  let ν := G.nearMass Q
  let res := 2*C*2^(-(M:ℝ))
  let f a := base+(∑ l, W l*U l a)+res*t*(ν a+P.mass/A)
  have hcard : (Fintype.card (Fin D → Bool):ℝ)= A := by simp [A]
  have hA₀ : 0 < A := by dsimp [A]; positivity
  have ht : 0 < t := by linarith [H.separation]
  have hα : 0 < α := by linarith [H.exponent]
  have hD₀ : (0:ℝ)< D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hK : 0< K₀ := lt_of_lt_of_le (by positivity) H.level_size
  have hw l : 0 ≤ W l := abs_nonneg _
  have hν : (∑ a, ν a) ≤ P.mass := by
    rw [show (∑ a, ν a)= Q.mass-far from G.mass_partition Q,hc.1]
    exact sub_le_self _ (G.farMeasure Q).mass_nonneg
  have hres : 0 ≤ res := by dsimp [res]; positivity
  have htest l := H.far_test_total m hη hsep _ (cert.level_lower l) (cert.level_upper l) Q hc hs
  have hfar (l : Fin M) : (∑ a, U l a) ≤ cap l*far+Fintype.card (Fin D → Bool)*E l := by
    rw [hcard]; exact htest l
  have hce (l : Fin M) := (H.at_level _ (cert.level_lower l) (cert.level_upper l)).2.2.2.1
  have h2t : 2*t ≠ 0 := by positivity
  have hcancel (v : ℝ) : 2*t*(v/(2*t))= v := by field_simp
  have herr (a : Fin D → Bool) : 2*t*(f a/(2*t)) ≤ base+(∑ l, W l*U l a)+res*t*(ν a+P.mass/Fintype.card (Fin D → Bool)) := by
    rw [hcard,hcancel]
  have hmean := average_measurement_bound (fun a => f a/(2*t)) ν U W cap E P.mass far t base res
    hw hres ht.le hν hfar herr
  have hcval := measurement_average_coefficients cert hK hα ht.le P.mass_nonneg H.precision.le hA
    (G.farMeasure Q).mass_nonneg hce
  simp only [hcancel,hcard] at hmean
  have hf (a : Fin D → Bool) : 0 ≤ f a := by
    have hu (l : Fin M) : 0 ≤ U l a := by
      apply WeightedPointSet.sum_nonneg
      intro y _
      exact (measuringU_bounds _ _ _ _ ((H.at_level _ (cert.level_lower l) (cert.level_upper l)).2.2.1)).1
    have hE (l : Fin M) : 0 ≤ E l := by
      have he₀ := H.precision.le
      have hmass := P.mass_nonneg
      have hlev := hK.le.trans (cert.level_lower l)
      dsimp [E]; positivity
    have hν' : 0≤ν a := sum_nonneg (fun i _ => sum_nonneg (fun j _ => (G.nearMeasure Q a i j).mass_nonneg))
    exact add_nonneg (add_nonneg (sum_nonneg fun l _ => mul_nonneg (hw l) (hE l))
      (sum_nonneg fun l _ => mul_nonneg (hw l) (hu l)))
      (mul_nonneg (mul_nonneg hres ht.le) (add_nonneg hν' (div_nonneg P.mass_nonneg hA₀.le)))
  have hR : average f ≤ R := hmean.trans hcval
  obtain ⟨good,hgood,hg⟩ := good_copies_of_mean f R hf hR
  refine ⟨good,hgood,?_⟩
  intro a ha θ hθ S
  exact (H.copy_error m hη hsep cert hC Q hc hs a S θ hθ).trans (hg a ha)

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
/-- Lemma 10.3 on the grid (22) with the scales (23). Every quantified
direction is in the pattern block, and the good set precedes all selections. -/
theorem lemma10_3 {B q D r M k z : ℕ} [NeZero B] [NeZero q] [NeZero D] [NeZero M]
    (m : (Fin r → Bool) → ℕ) (hm : ∀ x, 0< m x) (hz : 1 ≤ z)
    (ε t ξ τ κ K₀ C₀ U C : ℝ) (hκ : 0 < κ) (hκ₁ : κ ≤ 1/4)
    (H : MeasurementScale B q D M k ((z:ℝ)/2) ε t ξ τ (gridNeighborhoodRadius D (r+1) M κ) K₀)
    (hC₀ : 1 ≤ C₀) (hK₀ : K₀= C₀*t^2*(D:ℝ)^2) (hA : K₀^((z:ℝ)/2) ≤ (2:ℝ)^D)
    (hU : 0 < U) (hD : (D:ℝ) ≤ U*logScale k ε) (hd : ((r+1:ℕ):ℝ) ≤ U*logScale k ε)
    (hM : (M:ℝ) ≤ U*logScale k ε) (hres : (2:ℝ)^(-(M:ℝ)) ≤ ε)
    (hξd : ξ*Real.sqrt (r+1:ℕ) ≤ 1) (hτε : τ^2 ≤ ε) (hτη : τ ≤ gridNeighborhoodRadius D (r+1) M κ/4)
    (cert : InterpolationCertificate ((z:ℝ)/2) K₀ C M) (hC : 0 ≤ C) :
    let n := gridIndexCount B q D r m
    let G := section10GridGeometry (B:=B) (q:=q) (D:=D) (M:=M) m t ξ τ κ H.separation hκ hκ₁
    Lemma10_3At G (measurementEmbedding B q D r (n+1)) k z ε t
      (5*measurementRateConstant ((z:ℝ)/2) C C₀ (100*(2^(z:ℝ)+300)) U κ) := by
  intro n G Q hc hs
  let α := (z:ℝ)/2
  let η := gridNeighborhoodRadius D (r+1) M κ
  let L := logScale k ε
  let A := (2:ℝ)^D
  let Cfar := 100*((2:ℝ)^(z:ℝ)+300)
  let Cmeas := measurementRateConstant α C C₀ Cfar U κ
  let P := WeightedPointSet.ofFinset G.input
  have hb : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hkpre := H.centers
  have hk : 2 ≤ k := by omega
  have hlog := logScale_ge_one k (by omega) ε H.precision (by linarith [H.precision_small])
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hd' : (0:ℝ) < (r+1:ℕ) := by positivity
  have hM' : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨hη,hη₁,hsep⟩ := gridNeighborhood_bounds (D:=D) (d:=r+1) (M:=M) κ hκ hκ₁
  have hn : G.input.card = n := gridInput_card _ _ _ _ _ H.separation H.pattern_pos H.circle_pos
  have hcut : Q.supportSize< n+1 := by omega
  have hfar : (G.farMeasure Q).mass ≤ Cfar*ε*P.mass*t*D/η^2 := by
    rw [show P.mass=(G.input.card:ℝ) from WeightedPointSet.ofFinset_mass _]
    exact grid_localization_29 m hm ε t ξ τ η (z:ℝ) H.precision (by linarith [H.precision_small])
      H.separation H.pattern_pos.le (by nlinarith [H.pattern_small,sq_nonneg (ξ-1)]) hξd H.circle_pos.le
      hτη hτε hη hη₁ (by exact_mod_cast hz) (by omega) (by omega) hk Q hc hcut
  have hαz : 2*α=(z:ℝ) := by dsimp [α]; ring
  have hc' : IsCapacitatedCoreset P Q k (2*α) ε := hαz.symm ▸ hc
  obtain ⟨good,hgood,herr⟩ := H.good_copies m hη hsep cert hC hA Q hc' hcut
  have hbnd := measurement_rate_absorb hz hC hC₀ (by dsimp [Cfar]; positivity : 0≤ Cfar) hU hκ H.separation
    hlog P.mass_nonneg H.precision.le hD' hd' hM' hD hd hM hK₀ hA rfl hfar hres
  refine ⟨good,hgood,?_⟩
  intro a ha θ hθ S
  have hh := (herr a ha θ hθ S).trans (mul_le_mul_of_nonneg_left hbnd (by norm_num : (0:ℝ)≤10))
  have ht : 0 < t := by linarith [H.separation]
  have heq : t^(2-(z:ℝ))= t*t^(1-(z:ℝ)) := by
    calc
      _ = t^((1-(z:ℝ))+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add_one ht.ne']; ring
  change 2*t*|∑ i, ∑ j ∈ S i, G.projectionError Q a i j (measurementEmbedding B q D r (n+1) (θ i))| ≤
    10*(Cmeas*ε*P.mass*t^(2-(z:ℝ))*L^10) at hh
  rw [heq] at hh
  change _ ≤ (5*Cmeas)*ε*(G.input.card:ℝ)*t^(1-(z:ℝ))*L^10
  rw [← show P.mass=(G.input.card:ℝ) from WeightedPointSet.ofFinset_mass _]
  apply (mul_le_mul_iff_right₀ (show 0<2*t by positivity)).mp
  calc
    _ ≤ 10*(Cmeas*ε*P.mass*(t*t^(1-(z:ℝ)))*L^10) := hh
    _ = _ := by ring

end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Real
def section10PatternRadius (d : ℕ) : ℝ := (1/1024)/(d:ℝ)
def section10CircleRadius (η ε : ℝ) := min (η/8) (Real.sqrt ε/2)

/-- Circle and neighborhood radii are fixed before the coreset. -/
theorem grid_small_radii {D M d : ℕ} [NeZero D] [NeZero M] [NeZero d] (κ ε : ℝ)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1/1000000) (he : 0 < ε) :
    let ξ := section10PatternRadius d
    let η := κ/((D:ℝ)*M*(d:ℝ)^2)
    let τ := section10CircleRadius η ε
    0<ξ ∧ ξ^2≤1 ∧ ξ*sqrt d ≤ 1 ∧ 0<η ∧ η≤1 ∧ η*D≤1/1000000 ∧ ξ+η≤1/64 ∧
      η*D*M ≤ κ ∧ 0<τ ∧ τ^2≤1 ∧ τ^2≤ε ∧ τ≤η/4 := by
  intro ξ η τ
  have one (k : ℕ) [NeZero k] : (1:ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hD := one D
  have hM := one M
  have hd := one d
  have hξ : 0<ξ := by dsimp [ξ,section10PatternRadius]; positivity
  have hξ' : ξ ≤ 1/1024 := div_le_self (by norm_num) hd
  have hd' := one_le_pow₀ hd (n:=2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hcancel : η*(D:ℝ)*M=κ/(d:ℝ)^2 := by dsimp [η]; field_simp
  have hηM : η*D*M ≤ κ := by rw [hcancel]; exact div_le_self hκ.le hd'
  have hηD : η*D ≤ κ := (le_mul_of_one_le_right (by positivity) hM).trans hηM
  have hη₁ : η ≤ κ := (le_mul_of_one_le_right hη.le hD).trans hηD
  have hsqrt : sqrt (d:ℝ) ≤ (d:ℝ) := (Real.sqrt_le_iff).2 ⟨hd.trans' zero_le_one,by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg (α:=ℝ) d)]⟩
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ₁ : τ≤η/4 := (min_le_left _ _).trans (by linarith)
  have hτε : τ^2 ≤ ε := by
    have h := pow_le_pow_left₀ hτ.le (min_le_right (η/8) (sqrt ε/2)) 2
    nlinarith only [h,Real.sq_sqrt he.le,he]
  refine ⟨hξ,?_,?_,hη,by linarith,hηD.trans hκ₁,by linarith,hηM,hτ,?_,hτε,hτ₁⟩
  · exact (pow_le_pow_left₀ hξ.le (by linarith : ξ ≤ 1) 2).trans_eq (one_pow _)
  · have h := mul_le_mul_of_nonneg_left hsqrt hξ.le
    dsimp only [ξ,section10PatternRadius] at h
    rw [div_mul_cancel₀ _ (by linarith)] at h
    exact h.trans (by norm_num)
  · exact (pow_le_pow_left₀ hτ.le (by linarith : τ ≤ 1) 2).trans_eq (one_pow _)

/-- The pattern threshold in (35) is its genuine natural floor. -/
theorem projection_threshold_dimension (c : ℝ) (hc : 0< c) :
    ∃ d₀ : ℕ, ∀ j : ℕ, d₀ ≤ j →
      let N := (2:ℝ)^(2*j+1)
      let d := (2*j+2:ℕ)
      c*N/(2*(d:ℝ)^2) ≤ (⌊c*N/(d:ℝ)^2⌋₊:ℝ) := by
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<4)).eventually_lt_const
    (show 0< c/16 by positivity)
  obtain ⟨n₀,hn⟩ := Filter.eventually_atTop.mp hlim
  refine ⟨max n₀ 1,?_⟩
  intro j hj N d
  have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast (le_max_right n₀ 1).trans hj
  have hh := (div_lt_iff₀ (by positivity : 0 < (4:ℝ)^j)).mp (hn j ((le_max_left _ _).trans hj))
  have hn' : N=2*(4:ℝ)^j := by dsimp [N]; rw [pow_succ,pow_mul]; norm_num; ring
  have hd' : (d:ℝ) = 2*(j:ℝ)+2 := by dsimp [d]; push_cast; ring
  have h1 : 2*(d:ℝ)^2 ≤ c*N := by
    rw [hn',hd']
    nlinarith only [hh, mul_nonneg (show 0 ≤ (j:ℝ)-1 by linarith) (show 0 ≤ 12*(j:ℝ)+4 by linarith)]
  have hdp : (0:ℝ)< d := by rw [hd']; linarith
  have htwo := (le_div_iff₀ (sq_pos_of_pos hdp)).2 h1
  have hf := Nat.lt_floor_add_one (c*N/(d:ℝ)^2)
  have heq : c*N/(2*(d:ℝ)^2) = (c*N/(d:ℝ)^2)/2 := by ring
  rw [heq]; linarith

end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Real
/-- The constants here depend only on the exponent. The copy dimension
is minimal, and the number of interpolation levels is rounded upwards. -/
structure GridScaleConstants (z : ℕ) where
  level : ℝ
  dimension : ℝ
  neighborhood : ℝ
  precision : ℝ
  level_large : 20000 ≤ level
  level_window : 512 ≤ measurementWindowRadius ((z:ℝ)/2)*level
  dimension_large : 1 ≤ dimension
  dimension_pattern : 2/log 2+1 ≤ dimension
  dimension_levels : (1/log 2+1)+1 ≤ dimension
  neighborhood_pos : 0 < neighborhood
  neighborhood_small : neighborhood ≤ 1/1000000
  neighborhood_margin : 2*(2*((z:ℝ)/2)*3^(2*((z:ℝ)/2)-1))*sqrt level*neighborhood ≤ 1
  precision_pos : 0 < precision
  precision_small : precision ≤ 1
  precision_margin : precision*(level*dimension^4*2^((z:ℝ)/2)) ≤ (z:ℝ)/2
  copies : ∀ t L : ℝ, 2 ≤ t → 1 ≤ L → t ≤ exp L →
    ∃ D : ℕ, 1 ≤ D ∧ level^((z:ℝ)/2)*(t*D)^z ≤ (2:ℝ)^D ∧
      (∀ i : ℕ, 1 ≤ i → i < D → (2:ℝ)^i < level^((z:ℝ)/2)*(t*i)^z) ∧
      (D:ℝ) ≤ dimension*L ∧ (2:ℝ)^D ≤ 2*level^((z:ℝ)/2)*(t*D)^z

theorem grid_scale_constants (z : ℕ) (hz : 1 ≤ z) : Nonempty (GridScaleConstants z) := by
  let α := (z:ℝ)/2
  have hα : 0 < α := by
    dsimp [α]
    have h : (1:ℝ) ≤ z := by exact_mod_cast hz
    linarith
  let δ := measurementWindowRadius α
  have hδ : 0<δ := (measurementWindowRadius_spec hα).1
  let C₀ := max 20000 (512/δ)
  have hc : 20000 ≤ C₀ := le_max_left _ _
  have hC₀ : 1 ≤ C₀ := by linarith
  have hC := Real.one_le_rpow hC₀ hα.le
  obtain ⟨K,hK,hcopy⟩ := select_copy_dimension z _ hC
  let U := max K (max 1 (max (2/log 2+1) ((1/log 2+1)+1)))
  have huK : K ≤ U := le_max_left _ _
  have hu : max 1 (max (2/log 2+1) ((1/log 2+1)+1)) ≤ U := le_max_right _ _
  have hu' : 1 ≤ U := (le_max_left _ _).trans hu
  have hu'' := (le_max_right 1 _).trans hu
  let F := 2*(2*α*3^(2*α-1))*sqrt C₀
  let G := C₀*U^4*2^α
  have hf : 0< F := by dsimp [F]; positivity
  have hg : 0< G := by dsimp [G]; positivity
  let η := min (1/1000000) (1/F)
  let κ := min 1 (α/G)
  refine ⟨⟨C₀,U,η,κ,hc,?_,hu',(le_max_left _ _).trans hu'',(le_max_right _ _).trans hu'',
    lt_min (by norm_num) (by positivity),min_le_left _ _,?_,lt_min zero_lt_one (div_pos hα hg),
    min_le_left _ _,?_,?_⟩⟩
  · have h := (div_le_iff₀ hδ).mp (le_max_right 20000 (512/δ))
    simpa only [mul_comm,C₀,δ] using h
  · change F*η ≤ 1
    simpa only [mul_one_div_cancel hf.ne'] using mul_le_mul_of_nonneg_left (min_le_right (1/1000000:ℝ) (1/F)) hf.le
  · exact (le_div_iff₀ hg).mp (min_le_right 1 (α/G))
  · intro t L ht hL htl
    obtain ⟨D,hD,hlo,hmin,hdim,hhi⟩ := hcopy t L ht hL htl
    exact ⟨D,hD,hlo,hmin,hdim.trans (mul_le_mul_of_nonneg_right huK (by linarith)),hhi⟩

theorem grid_log_exp {k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (he : 0<ε) : 1/ε ≤ exp (logScale k ε) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ)/ε := by positivity
  calc
    _ ≤ (k:ℝ)/ε := div_le_div_of_nonneg_right hk' he.le
    _ = exp (log ((k:ℝ)/ε)) := (exp_log hp).symm
    _ ≤ _ := exp_le_exp.mpr (by dsimp [logScale]; linarith)

theorem GridScaleConstants.measurement {z B q k D d M : ℕ} [NeZero D] [NeZero d] [NeZero M]
    (c : GridScaleConstants z) (hz : 1 ≤ z) (ε t L : ℝ) (he : 0<ε) (he₁ : ε<1/4)
    (ht : 2≤ t) (hL : 1≤ L) (hb : (B:ℝ)≤ t^2) (hk : B+2*q+1 ≤ k)
    (hD : (D:ℝ)≤ c.dimension*L) (hM : (M:ℝ)≤ c.dimension*L)
    (hε : ε*t*L^(z+20) ≤ c.precision) :
    let η := gridNeighborhoodRadius D d M c.neighborhood
    let ξ := section10PatternRadius d
    let τ := section10CircleRadius η ε
    let K₀ := c.level*t^2*(D:ℝ)^2
    MeasurementScale B q D M k ((z:ℝ)/2) ε t ξ τ η K₀ := by
  intro η ξ τ K₀
  let α := (z:ℝ)/2
  have hf : 1 ≤ 2*α := by
    dsimp [α]
    have h : (1:ℝ) ≤ z := by exact_mod_cast hz
    linarith
  have hα : 0<α := by linarith
  have ht₀ : 0< t := by linarith
  have hd : (1:ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hdd := one_le_pow₀ hd (n:=2)
  have hc := c.level_large
  have hδ := (measurementWindowRadius_spec hα).1
  obtain ⟨hξ,hξ₁,_,hη,hη₁,hηD,hcol,hηDM,hτ,hτ₁,_,_⟩ :=
    grid_small_radii (D:=D) (M:=M) (d:=d) _ ε c.neighborhood_pos c.neighborhood_small he
  refine ⟨hf,he,he₁,ht,hb,hk,hξ,hξ₁,hτ,hτ₁,hη.le,hη₁,hηD,hcol,?_,?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg t)) (sq_nonneg _)
  · have hsize : t ≤ t^2*(D:ℝ)^2 := by nlinarith only [ht,sq_nonneg (t-1),mul_le_mul_of_nonneg_left hdd (sq_nonneg t)]
    have hh := mul_le_mul c.level_window hsize ht₀.le (by positivity : 0≤ measurementWindowRadius α*c.level)
    dsimp only [K₀]; linarith only [hh]
  · have hL' := pow_le_pow_right₀ hL (show 4 ≤ z+20 by omega)
    have hs := (mul_le_mul_of_nonneg_left hL' (mul_nonneg he.le ht₀.le)).trans hε
    have hf₁ : 0 ≤ c.level*c.dimension^4*2^α := by positivity
    have hcoeff := (mul_le_mul_of_nonneg_right hs hf₁).trans c.precision_margin
    have hfac : (D:ℝ)^2*(M:ℝ)^2 ≤ c.dimension^4*L^4 := by
      calc
        _ ≤ (c.dimension*L)^2*(c.dimension*L)^2 := by gcongr
        _ = _ := by ring
    have hmul := mul_le_mul_of_nonneg_left hfac (show 0≤ε*(c.level*t^2)*2^α by positivity)
    have hmul' := mul_le_mul_of_nonneg_right hcoeff ht₀.le
    dsimp only [K₀]; nlinarith only [hmul,hmul']
  · have hs : sqrt K₀= sqrt c.level*t*D := by
      rw [show K₀= c.level*(t*(D:ℝ))^2 by dsimp [K₀]; ring,Real.sqrt_mul (by linarith),Real.sqrt_sq (by positivity)]
      ring
    rw [hs]
    change η*(D:ℝ)*M ≤ c.neighborhood at hηDM
    have hfac := (mul_le_mul_of_nonneg_left hηDM
      (show 0≤2*(2*α*3^(2*α-1))*sqrt c.level by positivity)).trans c.neighborhood_margin
    have hh := mul_le_mul_of_nonneg_right hfac ht₀.le
    change 2*(2*α*3^(2*α-1))*η*(sqrt c.level*t*D)*M ≤ t
    nlinarith only [hh]
end CapacitatedCoresets
namespace CapacitatedCoresets
open Real
theorem GridScaleConstants.dimensions {z k : ℕ} (c : GridScaleConstants z)
    (hk : 1 ≤ k) (ε t : ℝ) (he : 0<ε) (he₁ : ε<1/4) (ht : 2≤ t)
    (hε : ε*t*logScale k ε^(z+20) ≤ c.precision) :
    let L := logScale k ε
    let M := ⌈(1/log 2+1)*L⌉₊
    1 ≤ M ∧ (M:ℝ) ≤ c.dimension*L ∧ (2:ℝ)^(-(M:ℝ)) ≤ ε ∧
    ∃ D : ℕ, 1 ≤ D ∧ (c.level*t^2*(D:ℝ)^2)^((z:ℝ)/2) ≤ (2:ℝ)^D ∧
      (D:ℝ) ≤ c.dimension*L ∧ (2:ℝ)^D ≤ 2*c.level^((z:ℝ)/2)*(t*D)^z ∧
      t^z ≤ (2:ℝ)^D := by
  intro L M
  have hL : 1 ≤ L := logScale_ge_one k hk ε he (by linarith)
  have hlog := grid_log_exp hk he
  have ht₀ : 0 < t := by linarith
  have htr : t ≤ 1/ε := by
    apply (le_div_iff₀ he).2
    have hh := (le_mul_of_one_le_right (mul_nonneg he.le ht₀.le) (one_le_pow₀ hL (n:=z+20))).trans hε
    linarith [c.precision_small]
  obtain ⟨hm,hmd,hmε⟩ := select_measurement_levels L ε hL he hlog
  obtain ⟨D,hD,hlo,_,hdim,hhi⟩ := c.copies t L ht hL (htr.trans hlog)
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hc := c.level_large
  have hpow : (c.level*t^2*(D:ℝ)^2)^((z:ℝ)/2)= c.level^((z:ℝ)/2)*(t*D)^z := by
    rw [show c.level*t^2*(D:ℝ)^2= c.level*(t*D)^2 by ring,Real.mul_rpow (by linarith) (sq_nonneg _),
      ← Real.rpow_natCast (t*(D:ℝ)) 2,← Real.rpow_mul (by positivity)]
    norm_num only [Nat.cast_ofNat]
    rw [show 2*((z:ℝ)/2)=(z:ℝ) by ring,Real.rpow_natCast]
  refine ⟨hm,hmd.trans (mul_le_mul_of_nonneg_right c.dimension_levels (by linarith)),hmε,D,hD,
    hpow ▸ hlo,hdim,hhi,?_⟩
  have hh := pow_le_pow_left₀ ht₀.le (le_mul_of_one_le_right ht₀.le hd) z
  have hc' := Real.one_le_rpow (by linarith : 1 ≤ c.level) (by positivity : 0≤(z:ℝ)/2)
  exact hh.trans ((le_mul_of_one_le_left (by positivity) hc').trans hlo)

def gridRows (k : ℕ) := k/4
def gridColumns (k : ℕ) (t : ℝ) := min (gridRows k) ⌊t^2⌋₊

theorem grid_rows_columns (k : ℕ) (t : ℝ) (hk : 4≤ k) (ht : 2≤ t) :
    let q := gridRows k
    let B := gridColumns k t
    1 ≤ q ∧ 1 ≤ B ∧ B+2*q+1≤ k ∧ (B:ℝ) ≤ t^2 ∧
      (k:ℝ)/8 ≤ q ∧ min (k:ℝ) (t^2)/8 ≤ B := by
  intro q B
  have hq : 1 ≤ q := by dsimp [q,gridRows]; omega
  have hqk : k ≤ 8*q := by dsimp [q,gridRows]; omega
  have hqr : (k:ℝ)/8 ≤ q := by
    have h : (k:ℝ) ≤ 8*(q:ℝ) := by exact_mod_cast hqk
    linarith
  have hfloor := Nat.floor_le (sq_nonneg t)
  have hfloor' := Nat.lt_floor_add_one (t^2)
  have ht₂ : 2 ≤ t^2 := by nlinarith [sq_nonneg (t-1)]
  have hlo : t^2/2 ≤ (⌊t^2⌋₊:ℝ) := by linarith
  have hB : 1 ≤ ⌊t^2⌋₊ := by exact_mod_cast (show (1:ℝ) ≤ (⌊t^2⌋₊:ℝ) by linarith)
  have hbcut : B ≤ ⌊t^2⌋₊ := min_le_right _ _
  refine ⟨hq,le_min hq hB,?_,(by exact_mod_cast hbcut : (B:ℝ) ≤ (⌊t^2⌋₊:ℝ)).trans hfloor,hqr,?_⟩
  · have hb : B ≤ q := min_le_left _ _
    dsimp [q,gridRows] at *
    omega
  · change _ ≤ ((min q ⌊t^2⌋₊ : ℕ):ℝ)
    rw [Nat.cast_min]
    exact le_min ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans hqr)
      ((div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans (by linarith))
end CapacitatedCoresets
namespace CapacitatedCoresets
open Real
/-- Simultaneous localization and measurement with uniform constants, after
fixing the multiplicities and dimensions and before a coreset is supplied. -/
theorem GridScaleConstants.estimates {z k D r : ℕ} [NeZero D] (c : GridScaleConstants z)
    (hz : 1 ≤ z) (hk : 4 ≤ k) (ε t : ℝ) (he : 0<ε) (he₁ : ε<1/4) (ht : 2≤ t)
    (hε : ε*t*logScale k ε^(z+20) ≤ c.precision)
    (M : ℕ) [NeZero M] (hM : (M:ℝ)≤ c.dimension*logScale k ε) (hr : (2:ℝ)^(-(M:ℝ)) ≤ ε)
    (hD : (D:ℝ)≤ c.dimension*logScale k ε) (hd : ((r+1:ℕ):ℝ)≤ c.dimension*logScale k ε)
    (hA : (c.level*t^2*(D:ℝ)^2)^((z:ℝ)/2) ≤ (2:ℝ)^D)
    (C : ℝ) (hC : 0< C) (interpolate : ∀ K : ℝ, 0< K → ∀ M : ℕ, 1≤ M → Nonempty (InterpolationCertificate ((z:ℝ)/2) K C M))
    (m : PatternIndex r → ℕ) (hm : ∀ x, 0< m x) :
    let B := gridColumns k t
    let q := gridRows k
    let κ := c.neighborhood
    let η := gridNeighborhoodRadius D (r+1) M κ
    let ξ := section10PatternRadius (r+1)
    let τ := section10CircleRadius η ε
    let Cfar := 100*((2:ℝ)^(z:ℝ)+300)
    let n := gridIndexCount B q D r m
    let G := section10GridGeometry (B:=B) (q:=q) (D:=D) (M:=M) m t ξ τ κ ht c.neighborhood_pos
      (by linarith [c.neighborhood_small])
    Lemma10_2At G k z ε t (Cfar*c.dimension^9/κ^2) 9 ∧
      Lemma10_3At G (measurementEmbedding B q D r (n+1)) k z ε t
        (5*measurementRateConstant ((z:ℝ)/2) C c.level Cfar c.dimension κ) := by
  intro B q κ η ξ τ Cfar n G
  obtain ⟨hq,hb,hcent,hcol,_,_⟩ := grid_rows_columns k t hk ht
  letI : NeZero B := ⟨Nat.ne_of_gt hb⟩
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hL := logScale_ge_one k (by omega) ε he (by linarith)
  have H := c.measurement (D:=D) (d:=r+1) (M:=M) hz ε t _ he he₁ ht hL hcol hcent hD hM hε
  obtain ⟨hξ,hsq,hξd,_,_,_,_,_,hτ,_,hτε,hτη⟩ := grid_small_radii (D:=D) (d:=r+1) (M:=M)
    κ ε c.neighborhood_pos c.neighborhood_small he
  have hκ : κ≤1/4 := by dsimp only [κ]; linarith [c.neighborhood_small]
  have hU := zero_lt_one.trans_le c.dimension_large
  have hc₀ := c.level_large
  have ht₀ : 0< t := by linarith
  have hD₀ : (0:ℝ)< D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hK : 0< c.level*t^2*(D:ℝ)^2 := by positivity
  obtain ⟨cert⟩ := interpolate _ hK M (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb' : B ≤ k := by change gridColumns k t ≤ k; omega
  have hq' : q ≤ k := by change gridRows k ≤ k; omega
  refine ⟨(lemma10_2 (B:=B) (q:=q) m hm t ε ξ τ κ c.dimension (by omega) hb' hq' hz ht he (by linarith)
    hξ (by nlinarith [sq_nonneg (section10PatternRadius (r+1)-1)]) hξd hτ hτε hτη c.neighborhood_pos hκ hU hD hd hM).2,?_⟩
  exact lemma10_3 m hm hz ε t ξ τ κ _ c.level c.dimension C c.neighborhood_pos hκ H
    (by linarith) rfl hA hU hD hd hM hr hξd hτε hτη cert hC.le
end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators Nat

namespace CapacitatedCoresets

def quadraticNode (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ 2

theorem reciprocal_quadraticNode_sum (M : ℕ) :
    (∑ j ∈ Finset.range M, 1 / quadraticNode j) ≤ 2 := by
  have hpoint (j : ℕ) : 1 / quadraticNode j ≤
      2 * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
    have h₁ : 0 < (j : ℝ) + 1 := by positivity
    have h₂ : 0 < (j : ℝ) + 2 := by positivity
    dsimp only [quadraticNode]
    apply (div_le_iff₀ (sq_pos_of_pos h₁)).mpr
    have heq : 2 * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) *
        ((j : ℝ) + 1) ^ 2 = 2 * ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
      field_simp
      <;> ring
    rw [heq]
    apply (le_div_iff₀ h₂).mpr
    linarith [show 0 ≤ (j : ℝ) from Nat.cast_nonneg j]
  have htel : (∑ j ∈ Finset.range M,
      (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2))) = 1 - 1 / ((M : ℝ) + 1) := by
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, add_assoc, one_add_one_eq_two]
      ring
  calc
    (∑ j ∈ Finset.range M, 1 / quadraticNode j) ≤
        ∑ j ∈ Finset.range M, 2 * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) :=
      Finset.sum_le_sum (fun j _ => hpoint j)
    _ = 2 * (1 - 1 / ((M : ℝ) + 1)) := by rw [← Finset.mul_sum, htel]
    _ ≤ 2 := by
      have hh : 0 ≤ 1 / ((M : ℝ) + 1) := by positivity
      linarith

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open scoped NNReal ENNReal

namespace CapacitatedCoresets

def binomialTruncation (p : ℝ) (M : ℕ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range M, Polynomial.C (Ring.choose p n) * Polynomial.X ^ n

theorem binomialTruncation_eval (p x : ℝ) (M : ℕ) :
    (binomialTruncation p M).eval x =
      (binomialSeries ℝ p).partialSum M x := by
  simp only [binomialTruncation, FormalMultilinearSeries.partialSum, binomialSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, smul_eq_mul]

/-- The geometric error estimate needed in the proof of Lemma 10.7. -/
theorem binomial_uniform_approximation (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∀ x : ℝ, |x| ≤ 1 / 4 →
      |(1 + x) ^ p - (binomialTruncation p M).eval x| ≤ C * (1 / 3 : ℝ) ^ M := by
  let r : ℝ≥0 := NNReal.mk (3 / 4) (by norm_num)
  have hr : (r : ℝ≥0∞) < 1 := by
    apply ENNReal.coe_lt_one_iff.mpr
    exact_mod_cast (show (r : ℝ) < 1 by norm_num [r])
  obtain ⟨a, ha, C, hC, happrox⟩ :=
    (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := p)).uniform_geometric_approx' hr
  refine ⟨C, hC, ?_⟩
  intro M x hx
  have hxball : x ∈ Metric.ball (0 : ℝ) r := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, r, NNReal.coe_mk]
    linarith
  have hratio₀ : 0 ≤ |x| / (r : ℝ) := by positivity
  have hratio : |x| / (r : ℝ) ≤ 1 / 3 := by
    dsimp [r]
    linarith
  have hbase : a * (|x| / (r : ℝ)) ≤ 1 / 3 := by
    calc
      a * (|x| / (r : ℝ)) ≤ 1 * (|x| / (r : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_lt ha.2) hratio₀
      _ ≤ 1 / 3 := by simpa only [one_mul] using hratio
  have hpows : (a * (|x| / (r : ℝ))) ^ M ≤ (1 / 3 : ℝ) ^ M := by
    gcongr
    · exact mul_nonneg (le_of_lt ha.1) hratio₀
  have hh := happrox x hxball M
  rw [binomialTruncation_eval]
  have hh' : |(1 + x) ^ p - (binomialSeries ℝ p).partialSum M x| ≤
      C * (a * (|x| / (r : ℝ))) ^ M := by
    simpa only [zero_add, Real.norm_eq_abs] using hh
  exact hh'.trans (mul_le_mul_of_nonneg_left hpows (le_of_lt hC))

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets

structure InterpolationNodes where
  node : ℕ → ℕ → ℝ
  weight : ℕ → ℕ → ℝ
  lower : ∀ M j, j < M → quadraticNode j ≤ node M j
  upper : ∀ M j, j < M → node M j ≤ (M:ℝ)^2
  bounded : ∀ M j, j < M → |weight M j| ≤ 2
  moment : ∀ M n, n < M → (∑ j ∈ Finset.range M, weight M j * node M j^n) =
    if n = 0 then 1 else 0

theorem geometric_interpolation_factor (M : ℕ) :
    2 * (M : ℝ) * (1 / 3 : ℝ) ^ M ≤ 4 * (1 / 2 : ℝ) ^ M := by
  have hb := one_add_mul_le_pow (a := (1 / 2 : ℝ)) (by norm_num) M
  norm_num only [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hb
  have hM : (M : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ M := by linarith
  have hh := mul_le_mul_of_nonneg_right hM (show 0 ≤ (1 / 3 : ℝ) ^ M by positivity)
  have heq : (3 / 2 : ℝ) ^ M * (1 / 3 : ℝ) ^ M = (1 / 2 : ℝ) ^ M := by
    rw [← mul_pow]
    norm_num
  have hh' : (M : ℝ) * (1 / 3 : ℝ) ^ M ≤ 2 * (1 / 2 : ℝ) ^ M := by
    calc
      (M : ℝ) * (1 / 3 : ℝ) ^ M ≤ 2 * ((3 / 2 : ℝ) ^ M * (1 / 3 : ℝ) ^ M) := by
        nlinarith only [hh]
      _ = _ := by rw [heq]
  linarith

namespace InterpolationNodes
variable (nodes : InterpolationNodes)
include nodes

private theorem node_one (M : ℕ) (j : Fin M) : 1 ≤ nodes.node M j := by
  apply le_trans _ (nodes.lower M j j.isLt)
  unfold quadraticNode
  nlinarith [Nat.cast_nonneg (α := ℝ) j.val]

private theorem node_pos (M : ℕ) (j : Fin M) : 0 < nodes.node M j :=
  lt_of_lt_of_le zero_lt_one (nodes.node_one M j)

private theorem abs_sum (M : ℕ) : (∑ j : Fin M, |nodes.weight M j|) ≤ 2*M := by
  calc
    _ ≤ ∑ _j : Fin M, (2:ℝ) := Finset.sum_le_sum fun j _ => nodes.bounded M j j.isLt
    _ = _ := by simp; ring

private theorem reciprocal_sum (M : ℕ) :
    (∑ j : Fin M, |nodes.weight M j| / nodes.node M j) ≤ 4 := by
  calc
    _ ≤ ∑ j : Fin M, 2 * (1 / quadraticNode j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_one_div]
      exact div_le_div₀ (by norm_num) (nodes.bounded M j j.isLt)
        (by unfold quadraticNode; positivity) (nodes.lower M j j.isLt)
    _ = 2 * ∑ j : Fin M, 1 / quadraticNode j := (Finset.mul_sum ..).symm
    _ ≤ 4 := by
      have h := reciprocal_quadraticNode_sum M
      rw [Finset.sum_range] at h
      linarith

def scaledNode (M : ℕ) (j : Fin M) : ℝ := nodes.node M j / (M : ℝ) ^ 2

theorem scaledNode_bounds (M : ℕ) (hM : 1 ≤ M) (j : Fin M) :
    0 < nodes.scaledNode M j ∧ nodes.scaledNode M j ≤ 1 := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 1) hM)
  have hn : 0 < nodes.node M j := nodes.node_pos M j
  constructor
  · exact div_pos hn (sq_pos_of_pos hMr)
  · apply (div_le_one₀ (sq_pos_of_pos hMr)).mpr
    exact nodes.upper M j j.isLt

theorem binomial_reproduction (p q : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    (∑ j : Fin M, nodes.weight M j *
      (binomialTruncation p M).eval (q * nodes.node M j)) = 1 := by
  have hh : (∑ j ∈ Finset.range M, nodes.weight M j *
      (binomialTruncation p M).eval (q * nodes.node M j)) = 1 := by
    simp only [binomialTruncation, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      (∑ n ∈ Finset.range M, ∑ j ∈ Finset.range M,
          nodes.weight M j * (Ring.choose p n * (q ^ n * nodes.node M j ^ n))) =
          ∑ n ∈ Finset.range M, (Ring.choose p n * q ^ n) *
            (∑ j ∈ Finset.range M, nodes.weight M j * nodes.node M j ^ n) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ n ∈ Finset.range M, (Ring.choose p n * q ^ n) * (if n = 0 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [nodes.moment M n (Finset.mem_range.mp hn)]
      _ = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro n hn hn₀
          rw [if_neg hn₀, mul_zero]
        · intro hn
          exact False.elim (hn (Finset.mem_range.mpr (by omega)))
  simpa only [Finset.sum_range] using hh

/-- Stable interpolation recovers the value at zero exponentially accurately. -/
theorem rpow_recovery (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ x : ℝ, |x| ≤ 1 / 4 →
      |(∑ j : Fin M, nodes.weight M j *
          (1 + nodes.scaledNode M j * x) ^ p) - 1| ≤
        C * (2 : ℝ) ^ (-(M : ℝ)) := by
  obtain ⟨C, hC, happrox⟩ := binomial_uniform_approximation p
  refine ⟨4 * C, by positivity, ?_⟩
  intro M hM x hx
  have hxj (j : Fin M) : |nodes.scaledNode M j * x| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (le_of_lt (nodes.scaledNode_bounds M hM j).1)]
    exact (mul_le_mul_of_nonneg_right (nodes.scaledNode_bounds M hM j).2
      (abs_nonneg x)).trans (by simpa only [one_mul] using hx)
  have hrepro : (∑ j : Fin M, nodes.weight M j *
      (binomialTruncation p M).eval (nodes.scaledNode M j * x)) = 1 := by
    calc
      (∑ j : Fin M, nodes.weight M j *
          (binomialTruncation p M).eval (nodes.scaledNode M j * x)) =
          ∑ j : Fin M, nodes.weight M j *
            (binomialTruncation p M).eval ((x / (M : ℝ) ^ 2) * nodes.node M j) := by
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        apply congrArg (fun v => (binomialTruncation p M).eval v)
        dsimp only [scaledNode]
        ring
      _ = 1 := nodes.binomial_reproduction p _ M hM
  have heq : (∑ j : Fin M, nodes.weight M j *
      (1 + nodes.scaledNode M j * x) ^ p) - 1 =
      ∑ j : Fin M, nodes.weight M j *
        ((1 + nodes.scaledNode M j * x) ^ p -
          (binomialTruncation p M).eval (nodes.scaledNode M j * x)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hrepro]
  rw [heq]
  calc
    |∑ j : Fin M, nodes.weight M j *
        ((1 + nodes.scaledNode M j * x) ^ p -
          (binomialTruncation p M).eval (nodes.scaledNode M j * x))| ≤
        ∑ j : Fin M, |nodes.weight M j| *
          |(1 + nodes.scaledNode M j * x) ^ p -
            (binomialTruncation p M).eval (nodes.scaledNode M j * x)| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun j : Fin M => nodes.weight M j *
          ((1 + nodes.scaledNode M j * x) ^ p -
            (binomialTruncation p M).eval (nodes.scaledNode M j * x))) Finset.univ
    _ ≤ ∑ j : Fin M, |nodes.weight M j| * (C * (1 / 3 : ℝ) ^ M) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (happrox M _ (hxj j)) (abs_nonneg _)
    _ = (∑ j : Fin M, |nodes.weight M j|) * (C * (1 / 3 : ℝ) ^ M) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * M) * (C * (1 / 3 : ℝ) ^ M) :=
      mul_le_mul_of_nonneg_right (nodes.abs_sum M) (by positivity)
    _ ≤ (4 * C) * (1 / 2 : ℝ) ^ M := by
      have hh := mul_le_mul_of_nonneg_left (geometric_interpolation_factor M) (le_of_lt hC)
      nlinarith only [hh]
    _ = (4 * C) * (2 : ℝ) ^ (-(M : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div_pow]
      simp only [one_div]

def interpolationLevel (K₀ : ℝ) (M : ℕ) (j : Fin M) : ℝ :=
  K₀ * (M : ℝ) ^ 2 / nodes.node M j

def interpolationCoefficient (α K₀ : ℝ) (M : ℕ) (j : Fin M) : ℝ :=
  (nodes.weight M j / α) * nodes.interpolationLevel K₀ M j ^ (1 - α)

theorem interpolationLevel_bounds (K₀ : ℝ) (hK : 0 < K₀) (M : ℕ) (hM : 1 ≤ M)
    (j : Fin M) :
    K₀ ≤ nodes.interpolationLevel K₀ M j ∧ nodes.interpolationLevel K₀ M j ≤ K₀ * (M : ℝ) ^ 2 := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 1) hM)
  have hn : 0 < nodes.node M j := nodes.node_pos M j
  have hnode₁ : 1 ≤ nodes.node M j := nodes.node_one M j
  have hnode₂ : nodes.node M j ≤ (M : ℝ) ^ 2 :=
    (div_le_one₀ (sq_pos_of_pos hMr)).mp (nodes.scaledNode_bounds M hM j).2
  constructor
  · apply (le_div_iff₀ hn).mpr
    exact mul_le_mul_of_nonneg_left hnode₂ (le_of_lt hK)
  · apply (div_le_iff₀ hn).mpr
    have hh := mul_le_mul_of_nonneg_left hnode₁
      (show 0 ≤ K₀ * (M : ℝ) ^ 2 by positivity)
    simpa only [mul_one] using hh

theorem interpolationLevel_pos (K₀ : ℝ) (hK : 0 < K₀) (M : ℕ) (hM : 1 ≤ M)
    (j : Fin M) : 0 < nodes.interpolationLevel K₀ M j :=
  hK.trans_le (nodes.interpolationLevel_bounds K₀ hK M hM j).1

theorem interpolationLevel_sum (K₀ : ℝ) (hK : 0 < K₀) (M : ℕ) :
    (∑ j : Fin M, |nodes.weight M j| * nodes.interpolationLevel K₀ M j) ≤
      4 * K₀ * (M : ℝ) ^ 2 := by
  calc
    (∑ j : Fin M, |nodes.weight M j| * nodes.interpolationLevel K₀ M j) =
        (K₀ * (M : ℝ) ^ 2) *
          (∑ j : Fin M, |nodes.weight M j| / nodes.node M j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [interpolationLevel]
      ring
    _ ≤ (K₀ * (M : ℝ) ^ 2) * 4 := mul_le_mul_of_nonneg_left
      (nodes.reciprocal_sum M) (by positivity)
    _ = _ := by ring

theorem interpolationCoefficient_abs (α K₀ : ℝ) (hα : 0 < α) (hK : 0 < K₀)
    (M : ℕ) (hM : 1 ≤ M) (j : Fin M) :
    |nodes.interpolationCoefficient α K₀ M j| =
      (|nodes.weight M j| / α) * nodes.interpolationLevel K₀ M j ^ (1 - α) := by
  rw [interpolationCoefficient, abs_mul, abs_div, abs_of_pos hα,
    abs_of_nonneg (Real.rpow_nonneg (le_of_lt (nodes.interpolationLevel_pos K₀ hK M hM j)) _)]

theorem interpolationCoefficient_cost (α K₀ : ℝ) (hα : 0 < α) (hK : 0 < K₀)
    (M : ℕ) (hM : 1 ≤ M) (j : Fin M) :
    |nodes.interpolationCoefficient α K₀ M j| * nodes.interpolationLevel K₀ M j ^ α =
      (|nodes.weight M j| * nodes.interpolationLevel K₀ M j) / α := by
  rw [nodes.interpolationCoefficient_abs α K₀ hα hK M hM j]
  calc
    (|nodes.weight M j| / α * nodes.interpolationLevel K₀ M j ^ (1 - α)) *
        nodes.interpolationLevel K₀ M j ^ α =
        (|nodes.weight M j| / α) *
          (nodes.interpolationLevel K₀ M j ^ (1 - α) * nodes.interpolationLevel K₀ M j ^ α) := by ring
    _ = (|nodes.weight M j| / α) * nodes.interpolationLevel K₀ M j := by
      rw [← Real.rpow_add (nodes.interpolationLevel_pos K₀ hK M hM j),
        sub_add_cancel, Real.rpow_one]
    _ = _ := by ring

theorem interpolationCoefficient_derivative (α K₀ : ℝ) (hα : 0 < α) (hK : 0 < K₀)
    (M : ℕ) (hM : 1 ≤ M) (j : Fin M) :
    |nodes.interpolationCoefficient α K₀ M j| * nodes.interpolationLevel K₀ M j ^ (α - 1) =
      |nodes.weight M j| / α := by
  rw [nodes.interpolationCoefficient_abs α K₀ hα hK M hM j]
  calc
    (|nodes.weight M j| / α * nodes.interpolationLevel K₀ M j ^ (1 - α)) *
        nodes.interpolationLevel K₀ M j ^ (α - 1) =
        (|nodes.weight M j| / α) *
          (nodes.interpolationLevel K₀ M j ^ (1 - α) * nodes.interpolationLevel K₀ M j ^ (α - 1)) := by ring
    _ = _ := by
      rw [← Real.rpow_add (nodes.interpolationLevel_pos K₀ hK M hM j),
        show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero, mul_one]

theorem interpolation_coefficient_bounds (α K₀ : ℝ) (hα : 0 < α) (hK : 0 < K₀)
    (M : ℕ) (hM : 1 ≤ M) :
    (∑ j : Fin M, |nodes.interpolationCoefficient α K₀ M j| * nodes.interpolationLevel K₀ M j ^ α) ≤
        (4 / α) * K₀ * (M : ℝ) ^ 2 ∧
    (∑ j : Fin M, |nodes.interpolationCoefficient α K₀ M j|) ≤
        (4 / α) * K₀ ^ (1 - α) * (M : ℝ) ^ 2 ∧
    (∑ j : Fin M, |nodes.interpolationCoefficient α K₀ M j| * nodes.interpolationLevel K₀ M j ^ (α - 1)) ≤
        (2 / α) * (M : ℝ) := by
  have hcost : (∑ j : Fin M, |nodes.interpolationCoefficient α K₀ M j| * nodes.interpolationLevel K₀ M j ^ α) ≤
      (4 / α) * K₀ * (M : ℝ) ^ 2 := by
    simp_rw [nodes.interpolationCoefficient_cost α K₀ hα hK M hM]
    rw [← Finset.sum_div]
    calc
      (∑ j : Fin M, |nodes.weight M j| * nodes.interpolationLevel K₀ M j) / α ≤
          (4 * K₀ * (M : ℝ) ^ 2) / α := div_le_div_of_nonneg_right
        (nodes.interpolationLevel_sum K₀ hK M) (le_of_lt hα)
      _ = _ := by ring
  have hmasspoint (j : Fin M) : |nodes.interpolationCoefficient α K₀ M j| ≤
      (K₀ ^ (-α) / α) * (|nodes.weight M j| * nodes.interpolationLevel K₀ M j) := by
    rw [nodes.interpolationCoefficient_abs α K₀ hα hK M hM j]
    have hp := Real.rpow_le_rpow_of_nonpos hK (nodes.interpolationLevel_bounds K₀ hK M hM j).1
      (show -α ≤ 0 by linarith)
    calc
      (|nodes.weight M j| / α) * nodes.interpolationLevel K₀ M j ^ (1 - α) =
          ((|nodes.weight M j| / α) * nodes.interpolationLevel K₀ M j) *
            nodes.interpolationLevel K₀ M j ^ (-α) := by
        rw [show 1 - α = 1 + (-α) by ring,
          Real.rpow_add (nodes.interpolationLevel_pos K₀ hK M hM j), Real.rpow_one]
        ring
      _ ≤ ((|nodes.weight M j| / α) * nodes.interpolationLevel K₀ M j) * K₀ ^ (-α) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg
          (div_nonneg (abs_nonneg _) (le_of_lt hα))
          (le_of_lt (nodes.interpolationLevel_pos K₀ hK M hM j)))
      _ = _ := by ring
  have hmass : (∑ j : Fin M, |nodes.interpolationCoefficient α K₀ M j|) ≤
      (4 / α) * K₀ ^ (1 - α) * (M : ℝ) ^ 2 := by
    have hp : K₀ ^ (-α) * K₀ = K₀ ^ (1 - α) := by
      calc
        K₀ ^ (-α) * K₀ = K₀ ^ (-α) * K₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = K₀ ^ ((-α) + 1) := (Real.rpow_add hK _ _).symm
        _ = K₀ ^ (1 - α) := by congr 1; ring
    calc
      (∑ j : Fin M, |nodes.interpolationCoefficient α K₀ M j|) ≤
          (K₀ ^ (-α) / α) *
            (∑ j : Fin M, |nodes.weight M j| * nodes.interpolationLevel K₀ M j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun j _ => hmasspoint j)
      _ ≤ (K₀ ^ (-α) / α) * (4 * K₀ * (M : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (nodes.interpolationLevel_sum K₀ hK M) (by positivity)
      _ = (4 / α) * (K₀ ^ (-α) * K₀) * (M : ℝ) ^ 2 := by ring
      _ = _ := by rw [hp]
  have hderiv : (∑ j : Fin M, |nodes.interpolationCoefficient α K₀ M j| *
      nodes.interpolationLevel K₀ M j ^ (α - 1)) ≤ (2 / α) * (M : ℝ) := by
    simp_rw [nodes.interpolationCoefficient_derivative α K₀ hα hK M hM]
    rw [← Finset.sum_div]
    calc
      (∑ j : Fin M, |nodes.weight M j|) / α ≤ (2 * M) / α :=
        div_le_div_of_nonneg_right (nodes.abs_sum M) (le_of_lt hα)
      _ = _ := by ring
  exact ⟨hcost, hmass, hderiv⟩

theorem interpolationLevel_ratio (K₀ v : ℝ) (hK : 0 < K₀) (M : ℕ) (hM : 1 ≤ M)
    (j : Fin M) :
    v / nodes.interpolationLevel K₀ M j = nodes.scaledNode M j * (v / K₀) := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 1) hM)
  have hn : 0 < nodes.node M j := nodes.node_pos M j
  dsimp only [interpolationLevel, scaledNode]
  field_simp [ne_of_gt hK, ne_of_gt hMr, ne_of_gt hn]
  <;> ring

theorem interpolationCoefficient_normalized_derivative (α K₀ v : ℝ)
    (hα : 0 < α) (hK : 0 < K₀) (M : ℕ) (hM : 1 ≤ M)
    (hv : |v| ≤ K₀ / 4) (j : Fin M) :
    nodes.interpolationCoefficient α K₀ M j * α *
        (nodes.interpolationLevel K₀ M j + v) ^ (α - 1) =
      nodes.weight M j * (1 + v / nodes.interpolationLevel K₀ M j) ^ (α - 1) := by
  let K := nodes.interpolationLevel K₀ M j
  have hKpos : 0 < K := nodes.interpolationLevel_pos K₀ hK M hM j
  have hKlower : K₀ ≤ K := (nodes.interpolationLevel_bounds K₀ hK M hM j).1
  have hvpos : 0 < K + v := by
    have hh := (abs_le.mp hv).1
    linarith
  have hratio : 0 ≤ 1 + v / K := by
    have heq : 1 + v / K = (K + v) / K := by field_simp <;> ring
    rw [heq]
    exact le_of_lt (div_pos hvpos hKpos)
  have hfactor : K + v = K * (1 + v / K) := by field_simp <;> ring
  change ((nodes.weight M j / α) * K ^ (1 - α)) * α * (K + v) ^ (α - 1) =
    nodes.weight M j * (1 + v / K) ^ (α - 1)
  rw [hfactor, Real.mul_rpow (le_of_lt hKpos) hratio]
  calc
    ((nodes.weight M j / α) * K ^ (1 - α)) * α *
        (K ^ (α - 1) * (1 + v / K) ^ (α - 1)) =
        nodes.weight M j * (K ^ (1 - α) * K ^ (α - 1)) *
          (1 + v / K) ^ (α - 1) := by field_simp <;> ring
    _ = _ := by
      rw [← Real.rpow_add hKpos, show (1 - α) + (α - 1) = 0 by ring,
        Real.rpow_zero, mul_one]

/-- The relative error estimate (26), uniformly in the level scale. -/
theorem interpolation_relative_recovery (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ K₀ : ℝ, 0 < K₀ → ∀ M : ℕ, 1 ≤ M →
      ∀ h u : ℝ, 0 ≤ u → |h| ≤ K₀ / 4 → |h - u| ≤ K₀ / 4 →
        |(∑ j : Fin M, nodes.interpolationCoefficient α K₀ M j *
            ((nodes.interpolationLevel K₀ M j + h) ^ α -
              (nodes.interpolationLevel K₀ M j + h - u) ^ α)) - u| ≤
          C * (2 : ℝ) ^ (-(M : ℝ)) * u := by
  obtain ⟨C, hC, hrecover⟩ := nodes.rpow_recovery (α - 1)
  refine ⟨C, hC, ?_⟩
  intro K₀ hK M hM h u hu hh hhu
  let F : ℝ → ℝ := fun v => (∑ j : Fin M,
    nodes.interpolationCoefficient α K₀ M j * (nodes.interpolationLevel K₀ M j + v) ^ α) - v
  let D : ℝ → ℝ := fun v => (∑ j : Fin M,
    nodes.interpolationCoefficient α K₀ M j * α * (nodes.interpolationLevel K₀ M j + v) ^ (α - 1)) - 1
  have hvbound (v : ℝ) (hv : v ∈ Set.Icc (h - u) h) : |v| ≤ K₀ / 4 := by
    apply abs_le.mpr
    have hlo := (abs_le.mp hhu).1
    have hhi := (abs_le.mp hh).2
    constructor <;> linarith [hv.1, hv.2]
  have hderiv (v : ℝ) (hv : v ∈ Set.Icc (h - u) h) : HasDerivAt F (D v) v := by
    have hterm (j : Fin M) : HasDerivAt
        (fun w => nodes.interpolationCoefficient α K₀ M j * (nodes.interpolationLevel K₀ M j + w) ^ α)
        (nodes.interpolationCoefficient α K₀ M j * α * (nodes.interpolationLevel K₀ M j + v) ^ (α - 1)) v := by
      have hpos : 0 < nodes.interpolationLevel K₀ M j + v := by
        have hl := (nodes.interpolationLevel_bounds K₀ hK M hM j).1
        have hv' := (abs_le.mp (hvbound v hv)).1
        linarith
      have hp := ((hasDerivAt_const v (nodes.interpolationLevel K₀ M j)).add
        (hasDerivAt_id v)).rpow_const (p := α) (Or.inl (ne_of_gt hpos))
      convert! hp.const_mul (nodes.interpolationCoefficient α K₀ M j) using 1 <;>
        simp only [Pi.add_apply, id_eq, zero_add, one_mul, mul_assoc]
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
    exact hs.sub (hasDerivAt_id v)
  have hD (v : ℝ) (hv : v ∈ Set.Icc (h - u) h) :
      |D v| ≤ C * (2 : ℝ) ^ (-(M : ℝ)) := by
    have hv' := hvbound v hv
    have habs : |v / K₀| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hK]
      exact (div_le_iff₀ hK).mpr (by linarith only [hv'])
    have heq : D v = (∑ j : Fin M, nodes.weight M j *
        (1 + nodes.scaledNode M j * (v / K₀)) ^ (α - 1)) - 1 := by
      dsimp only [D]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [nodes.interpolationCoefficient_normalized_derivative α K₀ v hα hK M hM hv' j,
        nodes.interpolationLevel_ratio K₀ v hK M hM j]
    rw [heq]
    exact hrecover M hM (v / K₀) habs
  have hLip := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := h - u) (b := h) (f := F) (f' := D) (C := C * (2 : ℝ) ^ (-(M : ℝ)))
    (fun v hv => (hderiv v hv).hasDerivWithinAt)
    (fun v hv => by simpa only [Real.norm_eq_abs] using hD v (Set.Ico_subset_Icc_self hv))
    h (show h ∈ Set.Icc (h - u) h from ⟨by linarith, le_refl h⟩)
  have hdiff : F h - F (h - u) =
      (∑ j : Fin M, nodes.interpolationCoefficient α K₀ M j *
        ((nodes.interpolationLevel K₀ M j + h) ^ α -
          (nodes.interpolationLevel K₀ M j + h - u) ^ α)) - u := by
    dsimp only [F]
    simp only [add_sub_assoc]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  simpa only [Real.norm_eq_abs, hdiff, sub_sub_cancel] using hLip

/-- Paper Lemma 10.7, for every positive real exponent. -/
theorem interpolate : Lemma10_7Statement := by
  intro α hα
  obtain ⟨R, hR, hrec⟩ := nodes.interpolation_relative_recovery α hα
  let C := 4 / α + R + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 4 / α ≤ C := by dsimp [C]; linarith
  have hC₂ : 2 / α ≤ C := by
    exact (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) (le_of_lt hα)).trans hC₁
  have hC₃ : R ≤ C := by
    dsimp [C]
    have hh : 0 < 4 / α := by positivity
    linarith
  refine ⟨C, hC, ?_⟩
  intro K₀ hK M hM
  obtain ⟨hcost, hmass, hderiv⟩ := nodes.interpolation_coefficient_bounds α K₀ hα hK M hM
  refine ⟨{
    level := nodes.interpolationLevel K₀ M
    coefficient := nodes.interpolationCoefficient α K₀ M
    level_lower := fun j => (nodes.interpolationLevel_bounds K₀ hK M hM j).1
    level_upper := fun j => (nodes.interpolationLevel_bounds K₀ hK M hM j).2
    cost_bound := ?_
    mass_bound := ?_
    derivative_bound := ?_
    recovery := ?_ }⟩
  · apply hcost.trans
    have hp := mul_le_mul_of_nonneg_right hC₁
      (show 0 ≤ K₀ * (M : ℝ) ^ 2 by positivity)
    nlinarith only [hp]
  · apply hmass.trans
    have hp := mul_le_mul_of_nonneg_right hC₁
      (show 0 ≤ K₀ ^ (1 - α) * (M : ℝ) ^ 2 by positivity)
    nlinarith only [hp]
  · exact hderiv.trans (mul_le_mul_of_nonneg_right hC₂ (Nat.cast_nonneg M))
  · intro h u hu hh hhu
    exact (hrec K₀ hK M hM h u hu hh hhu).trans (by
      have hp := mul_le_mul_of_nonneg_right hC₃
        (show 0 ≤ (2 : ℝ) ^ (-(M : ℝ)) * u by positivity)
      nlinarith only [hp])

end InterpolationNodes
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

/-- The finite second- and fourth-moment argument used to bound the radius
of each list before discretizing its entries. -/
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

/-- The first absolute moment of a normalized arbitrary projection on G. -/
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

private theorem average_commute {I J : Type*} [Fintype I] [Fintype J] (f : I → J → ℝ) :
    average (fun i => average (f i)) = average (fun j => average (fun i => f i j)) := by
  unfold average
  simp_rw [← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

theorem projectionTarget_mean_le (r : ℕ) (w : PatternIndex r → ℚ) (hw : ∀ i, (w i : ℝ) ≤ 2)
    (hw₀ : ∀ i, 0 ≤ (w i : ℝ)) :
    average (projectionTarget r w) ≤ 2 / Real.sqrt ((r+1:ℕ):ℝ) := by
  unfold projectionTarget
  rw [average_commute (fun u x => (w x : ℝ) * absProjection (cubeRep r u) (cubeRep r x))]
  calc
    _ ≤ average (fun _ : PatternIndex r => 2 / Real.sqrt ((r+1:ℕ):ℝ)) := average_mono (by
      intro x
      rw [average_scale]
      have h := (average_abs_projection_bounds r (cubeRep r x)).2
      rw [cubeRep_normSq, Real.sqrt_one] at h
      calc
        _ ≤ 2 * (1/Real.sqrt ((r+1:ℕ):ℝ)) := mul_le_mul (hw x) h
          (average_nonneg (fun _ => abs_nonneg _)) (by norm_num)
        _ = _ := by ring)
    _ = _ := average_const _

/-- Every list within the net-test precision lies in the radius-ten ball
in the sum of Euclidean norms, independently of its length. -/
theorem approximating_list_radius (r m : ℕ) (y : Fin m → Euclidean (r+1))
    (w : PatternIndex r → ℚ) (hw : ∀ i, 0 ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ 2) (ρ : ℝ)
    (hρ : ρ ≤ 1/Real.sqrt ((r+1:ℕ):ℝ))
    (hnear : average (fun θ => |projectionTarget r w θ - sparseProjection r m y θ|) ≤ ρ) :
    ∑ j, Real.sqrt (normSq (y j)) ≤ 10 := by
  let d := Real.sqrt ((r+1:ℕ):ℝ)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have herr : average (sparseProjection r m y) ≤ average (projectionTarget r w) + ρ := by
    have h := average_mono (f := sparseProjection r m y)
      (g := fun θ => projectionTarget r w θ + |projectionTarget r w θ - sparseProjection r m y θ|)
      (fun θ => by linarith [neg_abs_le (projectionTarget r w θ - sparseProjection r m y θ)])
    rw [average_add] at h
    linarith
  have hmean := projectionTarget_mean_le r w (fun i => (hw i).2) (fun i => (hw i).1)
  have hlow : (∑ j, Real.sqrt (normSq (y j))) / (Real.sqrt 3 * d) ≤ average (sparseProjection r m y) := by
    unfold sparseProjection
    rw [average_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => (average_abs_projection_bounds r (y j)).1
  have htotal : average (sparseProjection r m y) ≤ 3 / d := by
    calc
      _ ≤ average (projectionTarget r w) + ρ := herr
      _ ≤ 2/d + 1/d := add_le_add hmean hρ
      _ = _ := by ring
  have h := (div_le_iff₀ (mul_pos (Real.sqrt_pos.2 (by norm_num)) hd)).1 (hlow.trans htotal)
  have heq : (3/d)*(Real.sqrt 3*d) = 3*Real.sqrt 3 := by field_simp
  rw [heq] at h
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sq_nonneg (Real.sqrt 3 - 2)]

private theorem coordinate_abs_le_length {d : ℕ} (y : Euclidean d) (i : Fin d) :
    |y i| ≤ Real.sqrt (normSq y) := by
  apply (Real.le_sqrt (abs_nonneg _) (normSq_nonneg _)).2
  rw [sq_abs, pow_two]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)

private theorem projection_grid_error {d : ℕ} (θ u v : Euclidean d) (δ : ℝ)
    (hθ : normSq θ = 1) (h : ∀ i, |u i-v i| ≤ δ) :
    |absProjection θ u - absProjection θ v| ≤ (d:ℝ)*δ := by
  have hdiff : dot θ u - dot θ v = ∑ i, θ i * (u i-v i) := by
    simp [dot, mul_sub, Finset.sum_sub_distrib]
  apply le_trans (abs_abs_sub_abs_le_abs_sub _ _)
  rw [hdiff]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, 1*δ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (by simpa [hθ] using coordinate_abs_le_length θ i) (h i)
        (abs_nonneg _) (by norm_num)
    _ = _ := by simp

def projectionGrid (r m L : ℕ) (δ : ℝ) : Finset (PatternIndex r → ℝ) :=
  univ.image (fun g : Fin m → Fin (r+1) → Fin L =>
    sparseProjection r m (fun j i => -10 + ((g j i).val:ℝ)*δ))

theorem projectionGrid_card (r m L : ℕ) (δ : ℝ) :
    (projectionGrid r m L δ).card ≤ L ^ ((r+1)*m) := by
  classical
  unfold projectionGrid
  simpa [Fintype.card_fun, pow_mul] using (Finset.card_image_le
    (f := fun g : Fin m → Fin (r+1) → Fin L =>
      sparseProjection r m (fun j i => -10 + ((g j i).val:ℝ)*δ)) (s := univ))

theorem projectionGrid_covers (r m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (y : Fin m → Euclidean (r+1)) (hR : ∑ j, Real.sqrt (normSq (y j)) ≤ 10) :
    ∃ b ∈ projectionGrid r m (⌊20/δ⌋₊+1) δ, ∀ θ,
      |sparseProjection r m y θ-b θ| ≤ (m:ℝ) * (r+1:ℕ) * δ := by
  classical
  have hcoord (j : Fin m) (i : Fin (r+1)) : |y j i| ≤ 10 :=
    ((coordinate_abs_le_length (y j) i).trans (Finset.single_le_sum
      (fun k _ => Real.sqrt_nonneg (normSq (y k))) (Finset.mem_univ j))).trans hR
  let g (j : Fin m) (i : Fin (r+1)) : Fin (⌊20/δ⌋₊+1) :=
    ⟨⌊(y j i+10)/δ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hcoord j i)).2]) hδ.le))⟩
  let v (j : Fin m) (i : Fin (r+1)) := -10 + ((g j i).val:ℝ)*δ
  have hdiff (j : Fin m) (i : Fin (r+1)) : |y j i-v j i| ≤ δ := by
    have hlow : 0 ≤ (y j i+10)/δ := div_nonneg (by linarith [(abs_le.mp (hcoord j i)).1]) hδ.le
    have hlo := (le_div_iff₀ hδ).1 (Nat.floor_le hlow)
    have hhi := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((y j i+10)/δ))
    dsimp only [v, g]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨sparseProjection r m v, Finset.mem_image.mpr ⟨g, mem_univ _, rfl⟩, ?_⟩
  intro θ
  unfold sparseProjection
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin m, ((r+1:ℕ):ℝ)*δ := Finset.sum_le_sum fun j _ =>
      projection_grid_error _ _ _ δ (cubeRep_normSq r θ) (hdiff j)
    _ = _ := by simp; ring

theorem sparseProjection_pad {r m M : ℕ} (hm : m ≤ M) (y : Fin m → Euclidean (r+1)) :
    ∃ v : Fin M → Euclidean (r+1), sparseProjection r M v = sparseProjection r m y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨Fin.addCases y (fun _ : Fin k => 0), ?_⟩
  funext θ
  simp [sparseProjection, Fin.sum_univ_add, absProjection, dot]

private theorem net_mean_triangle {r : ℕ} (t a b : PatternIndex r → ℝ) (ρ e : ℝ)
    (ha : average (fun i => |t i-a i|) ≤ ρ) (hb : ∀ i, |a i-b i| ≤ e) :
    average (fun i => |t i-b i|) ≤ ρ+e := by
  have h := average_mono (f := fun i => |t i-b i|) (g := fun i => |t i-a i|+e)
    (fun i => (abs_sub_le _ (a i) _).trans (add_le_add_right (hb i) _))
  rw [average_add, average_const] at h
  linarith

def projectionSigma (r : ℕ) : ℝ := 1 / (4 * Real.sqrt ((2:ℝ)^r * ((r+1:ℕ):ℝ)^3))
def projectionPrecision (r : ℕ) : ℝ := projectionSigma r / 100
def projectionListSize (r : ℕ) : ℕ := ⌊(1/1000:ℝ) * 2^r / ((r+1:ℕ):ℝ)^2⌋₊
def projectionMesh (r : ℕ) : ℝ :=
  projectionPrecision r / (8 * ((projectionListSize r : ℝ) + 1) * (r+1:ℕ))

theorem projectionPrecision_pos (r : ℕ) : 0 < projectionPrecision r := by
  unfold projectionPrecision projectionSigma
  positivity

theorem projectionPrecision_le_radius (r : ℕ) :
    projectionPrecision r ≤ 1/Real.sqrt ((r+1:ℕ):ℝ) := by
  let d : ℝ := (r+1:ℕ)
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast (by omega : 1 ≤ r+1)
  have hv : d ≤ 2^r*d^3 := calc
    d ≤ d^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d*(d+1) by positivity)]
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hs := Real.sqrt_le_sqrt hv
  change 1 / (4*Real.sqrt (2^r*d^3)) / 100 ≤ 1/Real.sqrt d
  have h₁ : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
  have h₂ := h₁.trans_le hs
  field_simp
  linarith

private theorem list_size_upper (r : ℕ) :
    (projectionListSize r:ℝ) * ((r+1:ℕ):ℝ)^2 ≤ (2:ℝ)^r/1000 := by
  have h : (projectionListSize r:ℝ) ≤ (1/1000:ℝ)*2^r/((r+1:ℕ):ℝ)^2 :=
    Nat.floor_le (by positivity)
  have h' := (le_div_iff₀ (by positivity : 0 < ((r+1:ℕ):ℝ)^2)).1 h
  linarith

set_option maxHeartbeats 600000 in
theorem projectionGrid_small (r : ℕ) :
    (projectionGrid r (projectionListSize r) (⌊20/projectionMesh r⌋₊+1)
      (projectionMesh r)).card ≤ 2^(2^r) := by
  let d := r+1
  let m := projectionListSize r
  let δ := projectionMesh r
  let ρ := projectionPrecision r
  let P := (2:ℝ)^d
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (by dsimp [d]; omega : 1 ≤ d)
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hρ : 0 < ρ := projectionPrecision_pos _
  have hδ : 0 < δ := by change 0 < ρ / (8*((m:ℝ)+1)*d); positivity
  have hdim : (d:ℝ) ≤ P := by dsimp [P]; exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hN : (2:ℝ)^r ≤ P := pow_le_pow_right₀ (by norm_num) (by dsimp [d]; omega)
  have hsize := list_size_upper r
  change (m:ℝ)*(d:ℝ)^2 ≤ (2:ℝ)^r/1000 at hsize
  have hmp : (m:ℝ) ≤ P := by
    have hm₁ : (m:ℝ) ≤ m*(d:ℝ)^2 := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hd)
    linarith
  have hroot : Real.sqrt ((2:ℝ)^r * (d:ℝ)^3) ≤ P^2 := by
    apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    calc
      _ ≤ P * P^3 := mul_le_mul hN (pow_le_pow_left₀ (by positivity) hdim _) (by positivity) (by positivity)
      _ = _ := by ring
  have hinv : 1/ρ ≤ 400*P^2 := by
    change 1/(1/(4*Real.sqrt ((2:ℝ)^r*(d:ℝ)^3))/100) ≤ _
    simp only [one_div, div_eq_mul_inv, mul_inv_rev, inv_inv]
    linarith
  have hL : ⌊20/δ⌋₊+1 ≤ 2^(32*d) := by
    have hf := Nat.floor_le (show 0 ≤ 20/δ by positivity)
    have heq : 20/δ = (160*((m:ℝ)+1)*(d:ℝ))*(1/ρ) := by
      change 20/(ρ/(8*((m:ℝ)+1)*d)) = _
      field_simp
      <;> ring
    have h₁ : 20/δ ≤ (160*(2*P)*P)*(400*P^2) := by
      rw [heq]
      gcongr
      linarith
    have hP₄ : 1 ≤ P^4 := one_le_pow₀ hP
    have hf' : ((⌊20/δ⌋₊:ℕ):ℝ)+1 ≤ (2:ℝ)^(17+4*d) := by
      rw [pow_add, mul_comm 4 d, pow_mul]
      change _ ≤ 2^17*P^4
      nlinarith only [h₁, hf, hP₄]
    have hn : ⌊20/δ⌋₊+1 ≤ 2^(17+4*d) := by exact_mod_cast hf'
    exact hn.trans (Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega))
  have hexp : (32*d)*(d*m) ≤ 2^r := by
    have hn : 1000*(m:ℝ)*(d:ℝ)^2 ≤ (2:ℝ)^r := by linarith only [hsize]
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (d:ℝ))
    exact_mod_cast (by linarith only [hn,hp] : (32*(d:ℝ))*((d:ℝ)*m) ≤ (2:ℝ)^r)
  apply (projectionGrid_card _ _ _ _).trans
  change (⌊20/δ⌋₊+1)^(d*m) ≤ _
  calc
    _ ≤ (2^(32*d))^(d*m) := Nat.pow_le_pow_left hL _
    _ = _ := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

/-- Apply the net separation to any shorter list. Padding happens before
rounding, so a single finite cover suffices for all admissible list lengths. -/
theorem projection_hardness_of_net (r : ℕ) (w : PatternIndex r → ℚ)
    (hw : ∀ i, 1 < (w i:ℝ) ∧ (w i:ℝ) < 2)
    (hsep : ∀ b ∈ projectionGrid r (projectionListSize r) (⌊20/projectionMesh r⌋₊+1)
        (projectionMesh r),
      2*projectionPrecision r < average (fun θ => |projectionTarget r w θ-b θ|)) :
    ProjectionHardness r (1/1000) w := by
  intro m y hm
  have hN : (Fintype.card (PatternIndex r) : ℝ) = (2:ℝ)^r := by simp [pattern_card]
  rw [hN] at hm ⊢
  let M := projectionListSize r
  let ρ := projectionPrecision r
  let δ := projectionMesh r
  let d : ℝ := (r+1:ℕ)
  have hρ : 0 < ρ := projectionPrecision_pos r
  have hδ : 0 < δ := by change 0 < ρ/(8*((M:ℝ)+1)*d); dsimp only [d]; positivity
  have hM : m ≤ M := (Nat.le_floor hm)
  obtain ⟨v, hv⟩ := sparseProjection_pad hM y
  rw [← hv]
  by_contra! hbad
  have hs : 0 < Real.sqrt ((2:ℝ)^r * d^3) := by dsimp only [d]; positivity
  have hnear : average (fun θ => |projectionTarget r w θ-sparseProjection r M v θ|) ≤ ρ := by
    refine hbad.le.trans ?_
    change (1/1000) / Real.sqrt (2^r*d^3) ≤ (1/(4*Real.sqrt (2^r*d^3)))/100
    field_simp
    <;> linarith
  have hradius := approximating_list_radius r M v w
    (fun i => ⟨by linarith [(hw i).1], (hw i).2.le⟩) ρ (projectionPrecision_le_radius r) hnear
  obtain ⟨b, hb, hclose⟩ := projectionGrid_covers r M δ hδ v hradius
  have hmesh : (M:ℝ)*d*δ ≤ ρ := by
    change (M:ℝ)*d*(ρ/(8*((M:ℝ)+1)*d)) ≤ ρ
    have hd : 0 < d := by dsimp only [d]; positivity
    field_simp
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) hρ.le, hρ.le]
  have hsmall := net_mean_triangle (projectionTarget r w) (sparseProjection r M v) b
    ρ ρ hnear (fun θ => (hclose θ).trans hmesh)
  exact (hsep b hb).not_ge (by simpa [two_mul] using hsmall)
end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Finset Set Matrix
namespace CapacitatedCoresets

/-- The norm on target vectors in the volume proof is the mean absolute coordinate. -/
private def errorBall {ι : Type*} [Fintype ι] (v : ι → ℝ) (r : ℝ) :=
  {x : ι → ℝ | average (fun i => |x i-v i|) ≤ r}

private theorem errorBall_volume_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    volume (errorBall v r) ≤ ENNReal.ofReal ((2 * Real.exp 1 * r)^Fintype.card ι) := by
  let N := Fintype.card ι
  have hN : 0 < N := Fintype.card_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let B := {x : ι → ℝ | (∑ i, |x i|) ≤ r*N}
  have htrans : errorBall v r = (fun x => x + (-v)) ⁻¹' B := by
    ext x
    change (∑ i, |x i - v i|) / (N : ℝ) ≤ r ↔ ∑ i, |x i + -(v i)| ≤ r * N
    simp only [div_le_iff₀ hNR, sub_eq_add_neg]
  rw [htrans, measure_preimage_add_right]
  have hball := MeasureTheory.volume_sum_rpow_le (ι := ι) (p := 1) (by norm_num) (r*(N:ℝ))
  have hball' : volume B = (ENNReal.ofReal (r*N))^N * ENNReal.ofReal ((2:ℝ)^N / N.factorial) := by
    have hΓ : Real.Gamma (1+1) = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
    simpa [B, N, Real.Gamma_nat_eq_factorial, hΓ] using hball
  rw [hball', ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : (N:ℝ)^N ≤ (N.factorial:ℝ)*(Real.exp 1)^N := by
    have hh := (div_le_iff₀ (show 0 < (N.factorial : ℝ) by positivity)).1
      (Real.pow_div_factorial_le_exp (N:ℝ) (Nat.cast_nonneg N) N)
    have hex : Real.exp (N:ℝ) = (Real.exp 1)^N := by simpa using Real.exp_nat_mul 1 N
    simpa only [hex, mul_comm] using hh
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (N.factorial : ℝ))]
  calc
    _ = (2*r)^N * (N:ℝ)^N := by ring
    _ ≤ (2*r)^N * ((N.factorial:ℝ)*(Real.exp 1)^N) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private def weightCube (ι : Type*) := Set.pi Set.univ (fun _ : ι => Set.Ioo (1:ℝ) 2)

private theorem weightCube_volume (ι : Type*) [Fintype ι] :
    volume (weightCube ι) = 1 := by
  rw [weightCube, Real.volume_pi_Ioo]
  norm_num

/-- A union of at most 2^N small closed balls cannot cover the image of
the open unit weight cube under a linear map with determinant at least σ^N. -/
theorem rational_weights_avoid_net {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (Z : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (σ ρ : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hratio : 8 * Real.exp 1 * ρ < σ)
    (hdet : σ^(Fintype.card ι) ≤ |LinearMap.det Z|)
    (net : Finset (ι → ℝ)) (hnet : net.card ≤ 2^Fintype.card ι) :
    ∃ w : ι → ℚ, (∀ i, 1 < (w i : ℝ) ∧ (w i : ℝ) < 2) ∧
      ∀ b ∈ net, 2*ρ < average (fun i => |Z (fun j => (w j : ℝ)) i - b i|) := by
  classical
  let N := Fintype.card ι
  let U := ⋃ b ∈ net, errorBall b (2*ρ)
  have hU : volume U ≤ ENNReal.ofReal ((8 * Real.exp 1 * ρ)^N) := by
    calc
      _ ≤ ∑ b ∈ net, volume (errorBall b (2*ρ)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _b ∈ net, ENNReal.ofReal ((2 * Real.exp 1 * (2*ρ))^N) := by
        exact Finset.sum_le_sum fun b _ => errorBall_volume_le b _ (by positivity)
      _ = (net.card : ℝ≥0∞) * ENNReal.ofReal ((2 * Real.exp 1 * (2*ρ))^N) := by simp
      _ ≤ (2:ℝ≥0∞)^N * ENNReal.ofReal ((2 * Real.exp 1 * (2*ρ))^N) := by
        gcongr
        exact_mod_cast hnet
      _ = _ := by
        rw [show (2:ℝ≥0∞)^N = ENNReal.ofReal ((2:ℝ)^N) by simp,
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        congr 2
        ring
  have hZ : volume (Z '' weightCube ι) = ENNReal.ofReal |LinearMap.det Z| := by
    rw [Measure.addHaar_image_linearMap, weightCube_volume, mul_one]
  have hlt : volume U < volume (Z '' weightCube ι) := by
    rw [hZ]
    apply hU.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (pow_pos hσ _) hdet)).2
    exact (pow_lt_pow_left₀ hratio (by positivity) (Fintype.card_ne_zero)).trans_le hdet
  have hn : ¬ Z '' weightCube ι ⊆ U := fun h => hlt.not_ge (measure_mono h)
  obtain ⟨_, ⟨w, hw, rfl⟩, hwU⟩ := Set.not_subset.mp hn
  let O := weightCube ι ∩ Z ⁻¹' Uᶜ
  have hopen : IsOpen O := by
    apply IsOpen.inter (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
    apply IsOpen.preimage Z.continuous_of_finiteDimensional
    apply isOpen_compl_iff.mpr
    apply net.finite_toSet.isClosed_biUnion
    intro b _
    apply isClosed_le _ continuous_const
    unfold average
    fun_prop
  have hd : DenseRange (fun w : ι → ℚ => fun i => (w i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨w', hw'⟩ := hd.exists_mem_open hopen (show O.Nonempty from ⟨w, hw, hwU⟩)
  refine ⟨w', fun i => hw'.1 i (Set.mem_univ i), ?_⟩
  intro b hb
  apply lt_of_not_ge
  intro h
  exact hw'.2 (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, h⟩⟩)

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
open Finset Matrix
namespace CapacitatedCoresets

def projectionMatrix (r : ℕ) : Matrix (PatternIndex r) (PatternIndex r) ℝ :=
  fun θ x => absProjection (cubeRep r θ) (cubeRep r x) / (2:ℝ)^r

private def walshMatrix (r : ℕ) : Matrix (PatternIndex r) (PatternIndex r) ℝ :=
  fun θ s => walshCharacter s θ

def projectionEigenvalue (r : ℕ) (s : PatternIndex r) : ℝ :=
  (∑ u, projectionCubeKernel r u * walshCharacter s u) / (2 : ℝ)^r

theorem projectionMatrix_det (r : ℕ) :
    (projectionMatrix r).det = ∏ s, projectionEigenvalue r s := by
  classical
  let W := walshMatrix r
  have horth : W.transpose * W = Matrix.diagonal (fun _ : PatternIndex r => (2 : ℝ)^r) := by
    ext s t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, W, walshMatrix,
      walsh_orthogonality, Matrix.diagonal_apply]
  have hW : W.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, hz, mul_zero, Matrix.det_diagonal] at he
    exact (ne_of_gt (Finset.prod_pos (fun _ _ => pow_pos (by norm_num : (0:ℝ)<2) r))) he.symm
  have heigen : projectionMatrix r * W = W * Matrix.diagonal (projectionEigenvalue r) := by
    ext θ s
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact projection_matrix_walsh_eigenidentity r s θ
  have he := congrArg Matrix.det heigen
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (Matrix.det W)] at he
  exact mul_right_cancel₀ hW he

/-- Volume scaling of the linear map from pattern weights to targets. -/
theorem projectionMatrix_abs_det_lower (n : ℕ) :
    (1 / (4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)))^(2^(2*n+1)) ≤
      |(projectionMatrix (2*n+1)).det| := by
  rw [projectionMatrix_det, Finset.abs_prod]
  have h := Finset.prod_le_prod (s := (Finset.univ : Finset (PatternIndex (2*n+1))))
    (f := fun _ => 1/(4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)))
    (fun _ _ => by positivity)
    (fun s _ => projection_walsh_eigenvalue_lower n s)
  simpa [projectionEigenvalue, pattern_card] using h

theorem projectionMatrix_target (r : ℕ) (w : PatternIndex r → ℚ) (θ : PatternIndex r) :
    (projectionMatrix r).mulVec (fun i => (w i:ℝ)) θ = projectionTarget r w θ := by
  unfold Matrix.mulVec dotProduct projectionMatrix projectionTarget average
  simp only [pattern_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Lemma 10.6, with one absolute constant for both sparsity and error. -/
theorem lemma10_6 : Lemma10_6Statement := by
  refine ⟨1/1000, by norm_num, 2, ?_⟩
  intro r he hd
  obtain ⟨k,hk⟩ := he
  cases k with
  | zero => omega
  | succ n =>
    have hr : r = 2*n+1 := by omega
    subst r
    let r := 2*n+1
    let Z := (projectionMatrix r).toLin'
    let δ := projectionMesh r
    let net := projectionGrid r (projectionListSize r) (⌊20/δ⌋₊+1) δ
    have hdim : ((r+1:ℕ):ℝ) = 2*(n:ℝ)+2 := by dsimp [r]; push_cast; ring
    have hdet : (projectionSigma r)^(Fintype.card (PatternIndex r)) ≤ |LinearMap.det Z| := by
      rw [LinearMap.det_toLin', pattern_card]
      unfold projectionSigma
      rw [hdim]
      exact projectionMatrix_abs_det_lower n
    have hσ : 0 < projectionSigma r := by unfold projectionSigma; positivity
    have hρ := projectionPrecision_pos r
    have hratio : 8*Real.exp 1*projectionPrecision r < projectionSigma r := by
      unfold projectionPrecision
      nlinarith only [mul_lt_mul_of_pos_right Real.exp_one_lt_three hσ, hσ]
    have hcard : net.card ≤ 2^Fintype.card (PatternIndex r) := by
      rw [pattern_card]
      exact projectionGrid_small r
    obtain ⟨w, hw, havoid⟩ := rational_weights_avoid_net Z _ _ hσ hρ hratio hdet net hcard
    refine ⟨w, hw, projection_hardness_of_net r w hw ?_⟩
    intro b hb
    have h := havoid b hb
    simpa only [Z, Matrix.toLin'_apply, projectionMatrix_target] using h

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}
def patternProjection (y : GridEuclidean B q D r s) : Euclidean (r+1) :=
  fun i => fromCoordinates (V:=RealizedGridAxis B q D r s) y (.inr (.inr (.inr (.inl i))))

theorem patternProjection_pair (θ : Euclidean (r+1)) (y : GridEuclidean B q D r s) :
    absProjection (measurementEmbedding B q D r s θ) y = absProjection θ (@patternProjection B q D r s y) := by
  change |dot (toCoordinates (measurementPattern (B:=B) (q:=q) (D:=D) (s:=s) θ)) y|=_
  rw [dot_toCoordinates_left]
  simp [measurementPattern,patternProjection,absProjection,dot,gridBlocks,Fintype.sum_sum_type]

theorem signedPattern_vector (b : Bool) (x : PatternIndex r) (ξ : ℝ) :
    gridSigns (signedPattern b x) ξ = (if b then ξ else -ξ) • cubeRep r x := by
  funext i
  cases i using Fin.cases with
  | zero => cases b <;> simp [gridSigns,signedPattern,cubeSign,cubeRep] <;> ring
  | succ j => cases b <;> cases h : x j <;> simp [gridSigns,signedPattern,cubeSign,cubeRep,h] <;> ring

theorem patternProjection_site {m : PatternIndex r → ℕ} (g : GridGroup B q D) (v : PatternSite r m)
    (t ξ τ : ℝ) :
    @patternProjection B q D r s (toCoordinates (gridSite t ξ τ g v)) =
      (if v.2.1 then ξ else -ξ) • cubeRep r v.1 := by
  rw [← signedPattern_vector]
  funext i
  simp [patternProjection,fromCoordinates,toCoordinates,gridSite,gridIdeal,gridPerturbation,
    gridTupleOf,gridBlocks]

theorem patternSite_sum {m : PatternIndex r → ℕ} (f : PatternIndex r → ℝ) :
    (∑ v : PatternSite r m, f v.1) = ∑ x, 2*(m x:ℝ)*f x := by
  change (∑ v : Σ x : PatternIndex r, Bool × Fin (m x), f v.1) = _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply sum_congr rfl
  intro x _
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] <;> ring

theorem gridSite_pattern_value {m : PatternIndex r → ℕ} (g : GridGroup B q D) (v : PatternSite r m)
    (t ξ τ : ℝ) (hξ : 0<ξ) (θ : Euclidean (r+1)) :
    absProjection (measurementEmbedding B q D r s θ) (toCoordinates (gridSite (s:=s) t ξ τ g v)) =
      ξ*absProjection θ (cubeRep r v.1) := by
  rw [patternProjection_pair (B:=B) (q:=q) (D:=D) (r:=r) (s:=s) θ _,
    patternProjection_site (s:=s) g v t ξ τ,absProjection,dot_smul_right,abs_mul]
  cases hb : v.2.1 <;> simp [absProjection,abs_of_pos hξ]

theorem realized_group_projection (m : PatternIndex r → ℕ) (w : PatternIndex r → ℚ)
    (W₀ t ξ τ : ℝ) (hξ : 0<ξ) (hτ : 0<τ)
    (hm : ∀ x, (m x:ℝ) = W₀*(w x:ℝ)/(2*(Fintype.card (PatternIndex r):ℝ)))
    (g : GridGroup B q D) (θ : PatternIndex r) :
    (WeightedPointSet.ofFinset (gridGroupPoints s m t ξ τ g)).sum
      (absProjection (measurementEmbedding B q D r s (cubeRep r θ))) =
      (W₀*ξ)*projectionTarget r w θ := by
  let sites (v : PatternSite r m) := toCoordinates (gridSite (s:=s) t ξ τ g v)
  let φ := absProjection (measurementEmbedding B q D r s (cubeRep r θ))
  let f (x : PatternIndex r) := ξ*absProjection (cubeRep r θ) (cubeRep r x)
  have hs : Function.Injective sites := toCoordinates_injective.comp
    (gridSite_injective_group (s:=s) (m:=m) t ξ τ hξ hτ g)
  calc
    _ = ∑ v, φ (sites v) := by
      rw [WeightedPointSet.ofFinset_sum,gridGroupPoints]
      exact Finset.sum_image (fun i _ j _ he => hs he)
    _ = ∑ v : PatternSite r m, f v.1 := sum_congr rfl
      (fun v _ => gridSite_pattern_value (s:=s) g v t ξ τ hξ (cubeRep r θ))
    _ = ∑ x, 2*(m x:ℝ)*f x := patternSite_sum f
    _ = _ := by
      unfold projectionTarget average
      rw [← mul_div_assoc,Finset.mul_sum,Finset.sum_div]
      apply sum_congr rfl
      intro x hx
      rw [hm x]
      dsimp only [f]
      ring

/-- Each weighted representative contributes one vector on the normalized
pattern block. The construction also covers the empty restriction. -/
theorem weighted_sparse_projection (Q : WeightedPointSet (GridEuclidean B q D r s)) (a : ℝ) (ha : 0< a) :
    ∃ v : Fin Q.supportSize → Euclidean (r+1), ∀ θ : PatternIndex r,
      Q.sum (absProjection (measurementEmbedding B q D r s (cubeRep r θ))) = a*sparseProjection r Q.supportSize v θ := by
  let e : Q.support ≃ Fin Q.supportSize := Fintype.equivFinOfCardEq (by simp [WeightedPointSet.supportSize])
  let u (y : Q.support) := (Q.weight y/a) • @patternProjection B q D r s y
  refine ⟨fun i => u (e.symm i),?_⟩
  intro θ
  have h (y : Q.support) : a*absProjection (cubeRep r θ) (u y) =
      Q.weight y*absProjection (measurementEmbedding B q D r s (cubeRep r θ)) y := by
    dsimp only [u]
    rw [absProjection_smul _ _ _ (div_nonneg (Q.nonneg _) ha.le),patternProjection_pair]
    field_simp
  unfold sparseProjection
  rw [← e.sum_comp (fun i => absProjection (cubeRep r θ) (u (e.symm i)))]
  simp only [Equiv.symm_apply_apply,Finset.mul_sum,h]
  exact (Finset.sum_coe_sort Q.support _).symm

theorem realized_group_hardness {c W₀ t ξ τ : ℝ} (hW : 0< W₀) (hξ : 0<ξ) (hτ : 0<τ)
    (m : PatternIndex r → ℕ) (w : PatternIndex r → ℚ) (hard : ProjectionHardness r c w)
    (hm : ∀ x, (m x:ℝ) = W₀*(w x:ℝ)/(2*(Fintype.card (PatternIndex r):ℝ)))
    (g : GridGroup B q D) (Q : WeightedPointSet (GridEuclidean B q D r s))
    (hs : Q.supportSize ≤ ⌊c*Fintype.card (PatternIndex r)/((r+1:ℕ):ℝ)^2⌋₊)
    (hc : 0< c) :
    (W₀*ξ)*(c/Real.sqrt ((Fintype.card (PatternIndex r):ℝ)*((r+1:ℕ):ℝ)^3)) ≤
      average (fun θ : PatternIndex r => |Q.sum (absProjection (measurementEmbedding B q D r s (cubeRep r θ))) -
        (WeightedPointSet.ofFinset (gridGroupPoints s m t ξ τ g)).sum
          (absProjection (measurementEmbedding B q D r s (cubeRep r θ)))|) := by
  obtain ⟨v,hv⟩ := weighted_sparse_projection (B:=B) (q:=q) (D:=D) (r:=r) (s:=s) Q _ (mul_pos hW hξ)
  have hsr := (by exact_mod_cast hs : (Q.supportSize:ℝ) ≤ (⌊c*Fintype.card (PatternIndex r)/((r+1:ℕ):ℝ)^2⌋₊:ℝ)).trans
    (Nat.floor_le (by positivity))
  have h := projection_hardness_rescale (projectionTarget r w) (sparseProjection r Q.supportSize v) _ _
    (mul_nonneg hW.le hξ.le) (hard _ v hsr)
  simpa only [hv,realized_group_projection m w W₀ t ξ τ hξ hτ hm g] using h

end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Real
/-- The largest admissible cube in (23), expressed using the square root
u of the constant in front of the cardinality cutoff. -/
theorem grid_pattern_size (z j₀ : ℕ) (ε t L u : ℝ) (he : 0<ε) (ht : 2≤ t)
    (hL : 1≤ L) (heL : 1/ε ≤ exp L) (hu : 0< u) (hu₁ : u ≤ 1)
    (hadm : ε*t*L^(z+20) ≤ u/(2*4^j₀)) :
    let T := ε*t*L^(z+20)
    ∃ j : ℕ, j₀≤ j ∧ (2:ℝ)^(2*j+1) ≤ (u/T)^2 ∧ (u/T)^2 < 4*2^(2*j+1) ∧
      (∀ i : ℕ, (2:ℝ)^(2*i+1) ≤ (u/T)^2 → i ≤ j) ∧
      ((2*j+2:ℕ):ℝ) ≤ (2/log 2+1)*L := by
  intro T
  have ht' : 1 ≤ t := by linarith
  have hH := one_le_pow₀ hL (n:=z+20)
  have hT : 0< T := by dsimp [T]; positivity
  have hN : 1 ≤ (2:ℝ)*4^j₀ := by nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤4) (n:=j₀)]
  have hl := (le_div_iff₀ (by positivity : 0<(2:ℝ)*4^j₀)).mp hadm
  have hlow : 2*4^j₀ ≤ u/T := (le_div_iff₀ hT).2 (by linarith only [hl])
  have hlow' : 1 ≤ u/T := hN.trans hlow
  have hupper : u/T ≤ exp L := by
    apply le_trans _ heL
    apply (div_le_div_iff₀ hT he).2
    have h := (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le ht' hH) he.le)
    dsimp only [T]; nlinarith only [h,mul_le_mul_of_nonneg_right hu₁ he.le]
  apply select_pattern_dimension j₀ _ L (hlow.trans (by nlinarith only [hlow',sq_nonneg (u/T-1)])) hL
  rw [show 2*L= L+L by ring,exp_add,← sq]
  exact pow_le_pow_left₀ (div_nonneg hu.le hT.le) hupper 2

/-- Absorbing all logarithmic factors into the dimension cap when comparing
the selected-error budget against a single light group's signal. -/
theorem grid_error_scale {z : ℕ} {U L D d N A ε t u C : ℝ} (hU : 1≤ U) (hL : 1≤ L)
    (hD : 0≤ D) (hDl : D≤ U*L) (hd : 1≤ d) (hdl : d≤ U*L) (hN : 0< N)
    (hε : 0<ε) (ht : 0< t) (hu : 0< u) (hC : 0≤ C)
    (hA : A≤2*C*(t*D)^z) (hN' : N≤(u/(ε*t*L^(z+20)))^2) :
    ε*A*t^(1-(z:ℝ))*L^10*Real.sqrt (N*d^3)*d ≤ 2*C*U^(z+3)*u := by
  have hL₀ := zero_lt_one.trans_le hL
  have hU₀ := zero_lt_one.trans_le hU
  have hd₀ := zero_lt_one.trans_le hd
  have hroot : sqrt (N*d^3) ≤ sqrt N*d^2 := by
    rw [Real.sqrt_mul hN.le]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg N)
    apply Real.sqrt_le_iff.mpr
    refine ⟨sq_nonneg _,?_⟩
    rw [← pow_mul]
    exact pow_le_pow_right₀ hd (by decide : 3≤2*2)
  have hNs : sqrt N ≤ u/(ε*t*L^(z+20)) := Real.sqrt_le_iff.mpr ⟨by positivity,hN'⟩
  have hr := hroot.trans (mul_le_mul_of_nonneg_right hNs (sq_nonneg d))
  have hA' := mul_le_mul_of_nonneg_left hA hε.le
  have hA'' := mul_le_mul_of_nonneg_right hA' (Real.rpow_nonneg ht.le (1-(z:ℝ)))
  have hA''' := mul_le_mul_of_nonneg_right hA'' (pow_nonneg hL₀.le 10)
  have hupper := mul_le_mul_of_nonneg_right
    (mul_le_mul hA''' hr (Real.sqrt_nonneg _) (by positivity)) hd₀.le
  apply hupper.trans
  have htp : t^z*t^(1-(z:ℝ)) = t := by
    rw [← Real.rpow_natCast t z,← Real.rpow_add ht,show (z:ℝ)+(1-(z:ℝ))=1 by ring,Real.rpow_one]
  have heq : ε*(2*C*(t*D)^z)*t^(1-(z:ℝ))*L^10*(u/(ε*t*L^(z+20))*d^2)*d =
      (2*C*u)*(D^z*d^3*L^10)/L^(z+20) := by
    have hx : t^(1-(z:ℝ))= t/t^z := (eq_div_iff (pow_ne_zero _ ht.ne')).2 (by linarith only [htp])
    rw [mul_pow,hx]
    field_simp <;> ring
  rw [heq]
  apply (div_le_iff₀ (pow_pos hL₀ _)).2
  have hfac : D^z*d^3*L^10 ≤ U^(z+3)*L^(z+20) := by
    calc
      _ ≤ (U*L)^z*(U*L)^3*L^10 := by gcongr
      _ = U^(z+3)*L^(z+13) := by rw [pow_add U,pow_add L,mul_pow,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hfac (show 0≤2*C*u by positivity)]
end CapacitatedCoresets
namespace CapacitatedCoresets
open Real
/-- Equation (35), with both natural floors retained in the calculation. -/
theorem grid_parametric_rate {z : ℕ} {k q B A N d m t ε L U c u : ℝ}
    (hk : 0≤ k) (hε : 0<ε) (ht : 0< t) (hL : 1≤ L) (hU : 0< U)
    (hc : 0< c) (hu : 0< u) (hA : t^z≤ A) (hq : k/8≤ q) (hB : min k (t^2)/8 ≤ B)
    (hN : 0< N) (hNu : (u/(ε*t*L^(z+20)))^2 ≤ 4*N) (hd : 0< d) (hdl : d≤ U*L)
    (hm : c*N/(2*d^2) ≤ m) :
    (c*u^2/(5120*U^2))*(k*ε^(-2:ℝ)*min k (t^2)*t^((z:ℝ)-2))/L^(2*(z+20)+2)
      ≤ (1/10)*A*q*B*m := by
  let J := min k (t^2)
  have hJ : 0≤ J := le_min hk (sq_nonneg t)
  have hq' : 0≤ q := (by positivity : 0≤ k/8).trans hq
  have hB' : 0≤ B := (by positivity : 0≤ J/8).trans hB
  have hL₀ := zero_lt_one.trans_le hL
  have hA₀ := (pow_nonneg ht.le z).trans hA
  have hm₀ := (by positivity : 0≤ c*N/(2*d^2)).trans hm
  have hN' : u^2/(4*(ε*t*L^(z+20))^2) ≤ N := by
    apply (div_le_iff₀ (by positivity)).2
    rw [div_pow] at hNu
    linarith only [(div_le_iff₀ (by positivity : 0<(ε*t*L^(z+20))^2)).mp hNu]
  have hml : c*(u^2/(4*(ε*t*L^(z+20))^2))/(2*(U*L)^2) ≤ m := by
    apply le_trans _ hm
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hN' hc.le) (by positivity)
    gcongr
  have hsmall : 0≤ c*(u^2/(4*(ε*t*L^(z+20))^2))/(2*(U*L)^2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hA (show (0:ℝ)≤1/10 by norm_num)
  have h2 := mul_le_mul h1 hq (by positivity) (by positivity)
  have h3 := mul_le_mul h2 hB (by positivity : 0≤ J/8) (by positivity)
  have hprod := mul_le_mul h3 hml hsmall (by positivity)
  apply le_trans _ hprod
  apply le_of_eq
  rw [Real.rpow_neg hε.le,Real.rpow_two,Real.rpow_sub ht,Real.rpow_natCast,Real.rpow_two,
    pow_add L,mul_comm 2 (z+20),pow_mul L]
  field_simp
  <;> ring
end CapacitatedCoresets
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

/-- The integer reference mass can be made arbitrarily large while all
`W0 * omega_x / (2 N)` are natural numbers. -/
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
open scoped BigOperators
namespace CapacitatedCoresets

/-- Apply the proved interpolation lemma with a positive uniform constant. -/
theorem lemma10_7 : Lemma10_7Statement := by
  intro α hα
  obtain ⟨C, hC⟩ := PriceCapacities.LowerBound.lemma_10_7 α hα
  let B := max 1 C
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hCB : C ≤ B := le_max_right _ _
  refine ⟨B, hB, ?_⟩
  intro K₀ hK M hM
  obtain ⟨K, γ, hlevels, hrec, hcost, hmass, hder⟩ := hC K₀ hK M hM
  refine ⟨⟨K, γ, fun l => (hlevels l).1, fun l => (hlevels l).2, ?_, ?_, ?_, ?_⟩⟩
  · exact hcost.trans (by gcongr)
  · exact hmass.trans (by gcongr)
  · exact hder.trans (by gcongr)
  · intro h u hu hh hhu
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    exact (hrec u h hu hh hhu).trans (by gcongr)

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
/-- The masses in (24) are integer multiplicities, identical on the two signs.
The reference mass can exceed any specified lower bound. -/
theorem grid_reference_mass {r : ℕ} (w : PatternIndex r → ℚ) (hw : ∀ x, 1<(w x:ℝ) ∧ (w x:ℝ)<2)
    (lower : ℝ) :
    ∃ W₀ : ℕ, 0< W₀ ∧ lower ≤ (W₀:ℝ) ∧ ∃ m : PatternIndex r → ℕ, (∀ x, 0< m x) ∧
      (∀ x, (m x:ℝ)=(W₀:ℝ)*(w x:ℝ)/(2*(Fintype.card (PatternIndex r):ℝ))) ∧
      (W₀:ℝ) ≤ (2*∑ x, m x:ℕ) ∧ ((2*∑ x, m x:ℕ):ℝ) ≤ 2*W₀ := by
  let N := Fintype.card (PatternIndex r)
  have hp : 0< N := Fintype.card_pos
  have hN : (0:ℝ)< N := by exact_mod_cast hp
  obtain ⟨W,hW,hl,m,hm⟩ := rational_pattern_multiplicities w (fun x => by exact_mod_cast (show (0:ℝ)≤(w x:ℝ) by linarith [(hw x).1])) N hp lower
  have hW' : (0:ℝ)< W := by exact_mod_cast hW
  have hpos x : 0 < m x := by
    have h : 0<(m x:ℝ) := by rw [hm]; exact div_pos (mul_pos hW' (by linarith [(hw x).1])) (by positivity)
    exact_mod_cast h
  have hpoint x : (W:ℝ)/N ≤ 2*m x ∧ 2*(m x:ℝ) ≤ 2*W/N := by
    rw [hm]
    constructor <;> field_simp
    · exact (hw x).1.le
    · exact (hw x).2.le
  have h₁ := sum_le_sum (s:=univ) fun x _ => (hpoint x).1
  have h₂ := sum_le_sum (s:=univ) fun x _ => (hpoint x).2
  have hsum (v : ℝ) : (∑ _ : PatternIndex r, v/(N:ℝ)) = v := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    change (N:ℝ)*(v/N)= v
    field_simp
  rw [hsum,← Finset.mul_sum] at h₁
  rw [hsum,← Finset.mul_sum] at h₂
  exact ⟨W,hW,hl,m,hpos,hm,by exact_mod_cast h₁,by exact_mod_cast h₂⟩

/-- Change the copy labels to the finite enumeration used by the original
certificate interface. All sets and distances in the Euclidean space agree. -/
def GroupGeometry.reindexCopies {d : ℕ} {A A' I J : Type*} [Fintype A] [Fintype A'] [Fintype I] [Fintype J]
    (G : GroupGeometry d A I J) (e : A' ≃ A) : GroupGeometry d A' I J where
  input := G.input
  group a := G.group (e a)
  subset_input a := G.subset_input (e a)
  covers_input p hp := by
    obtain ⟨a,i,j,h⟩ := G.covers_input p hp
    exact ⟨e.symm a,i,j,by simpa using h⟩
  radius := G.radius
  radius_pos := G.radius_pos
  disjoint_neighborhoods p q hn := by
    apply G.disjoint_neighborhoods (e p.1,p.2) (e q.1,q.2)
    exact fun h => hn (Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun u : A × I × J => u.2) h))

set_option maxHeartbeats 600000 in
/-- Construction of the original fixed-template certificate from one grid.
Only the choice of the large set of copies depends on the coreset. -/
theorem grid_counting_analysis {k z B q D r n : ℕ} {ε t bound c W ξ τ C : ℝ}
    (m : PatternIndex r → ℕ) (w : PatternIndex r → ℚ) (hard : ProjectionHardness r c w)
    (hm : ∀ x, (m x:ℝ)= W*(w x:ℝ)/(2*(Fintype.card (PatternIndex r):ℝ)))
    (G : GroupGeometry (Fintype.card (RealizedGridAxis B q D r (n+1))) (Fin D → Bool) (Fin q) (Fin B))
    (hgroup : ∀ a i j, G.group a i j= gridGroupPoints (n+1) m t ξ τ (a,i,j))
    (hn : G.input.card= n) (hW : 0< W) (hξ : 0<ξ) (hτ : 0<τ) (hc : 0< c)
    (hlarge : (k:ℝ)/ε ≤ n) (htriv : bound ≤ n)
    (hmeas : Lemma10_3At G (measurementEmbedding B q D r (n+1)) k z ε t C)
    (hbudget : 2*(C*ε*n*t^(1-(z:ℝ))*logScale k ε^10) ≤ (q:ℝ)*B*
      ((W*ξ)*(c/Real.sqrt ((Fintype.card (PatternIndex r):ℝ)*((r+1:ℕ):ℝ)^3)))/2)
    (hrate : bound ≤ (1/10:ℝ)*(2:ℝ)^D*q*B*(⌊c*Fintype.card (PatternIndex r)/((r+1:ℕ):ℝ)^2⌋₊:ℝ)) :
    Nonempty (CapacitatedInputAnalysis k z ε bound) := by
  classical
  let A := Fintype.card (Fin D → Bool)
  let N := Fintype.card (PatternIndex r)
  let e := (Fintype.equivFin (Fin D → Bool)).symm
  let v := (Fintype.equivFin (PatternIndex r)).symm
  let ρ := (W*ξ)*(c/Real.sqrt ((N:ℝ)*((r+1:ℕ):ℝ)^3))
  have hN : (0:ℝ)< N := by exact_mod_cast (Fintype.card_pos : 0< Fintype.card (PatternIndex r))
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  let model : CapacitatedTemplate G.input bound := {
    copies := A, rows := q, columns := B, samples := N, patternDimension := r+1,
    samples_pos := Fintype.card_pos, geometry := G.reindexCopies e, input_eq := rfl,
    patternEmbedding := measurementEmbedding B q D r (n+1),
    direction := fun i => cubeRep r (v i), unit_direction := fun i => cubeRep_normSq r (v i),
    threshold := ⌊c*N/((r+1:ℕ):ℝ)^2⌋₊, signal := ρ,
    error := C*ε*n*t^(1-(z:ℝ))*logScale k ε^10, signal_pos := hρ, error_budget := hbudget,
    numerical_rate := by simpa only [A,N,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using hrate }
  refine ⟨⟨_,G.input,hn.symm ▸ hlarge,n,hn.symm.le,htriv,model,?_⟩⟩
  intro Q hcore hs
  obtain ⟨good,hgood,hmeasure⟩ := hmeas Q hcore (by omega)
  refine ⟨⟨good.map e.symm.toEmbedding,by simpa only [card_map] using hgood,?_,?_⟩⟩
  · intro a i j hlight
    let T := G.nearMeasure Q (e a) i j
    have h := realized_group_hardness (t:=t) (B:=B) (q:=q) (D:=D) (r:=r) (s:=n+1) hW hξ hτ m w hard hm (e a,i,j) T hlight hc
    change ρ ≤ average (fun θ : Fin N => |G.projectionError Q (e a) i j (measurementEmbedding B q D r (n+1) (cubeRep r (v θ)))|)
    let f (θ : PatternIndex r) := |G.projectionError Q (e a) i j (measurementEmbedding B q D r (n+1) (cubeRep r θ))|
    change ρ ≤ average (fun θ => f (v θ))
    have hav : average (fun θ => f (v θ)) = average f := by unfold average; rw [v.sum_comp f,Fintype.card_congr v]
    rw [hav]
    simpa only [f,GroupGeometry.projectionError,hgroup] using h
  · intro a ha θ hθ S
    have hg : e a ∈ good := by
      obtain ⟨a',ha',he⟩ := mem_map.mp ha
      change e.symm a'= a at he
      simpa [← he] using ha'
    have hh := hmeasure (e a) hg θ hθ S
    rw [hn] at hh
    exact hh
end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
theorem ProjectionHardness.mono {r : ℕ} {w : PatternIndex r → ℚ} {c c' : ℝ}
    (h : ProjectionHardness r c w) (hc : c'≤ c) : ProjectionHardness r c' w := by
  intro m v hm
  have h₁ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (Fintype.card (PatternIndex r)) (α:=ℝ))
  exact (div_le_div_of_nonneg_right hc (sqrt_nonneg _)).trans
    (h _ _ (hm.trans (div_le_div_of_nonneg_right h₁ (sq_nonneg _))))

theorem grid_index_estimates {r B q D : ℕ} (m : PatternIndex r → ℕ) (hm : ∀ x, 0< m x)
    (W : ℝ) (hWl : W ≤ (2*∑ x, m x:ℕ)) (hWu : ((2*∑ x, m x:ℕ):ℝ) ≤ 2*W)
    (hq : 1≤ q) (hB : 1≤ B) (c : ℝ) (hc : 0< c) (hc₁ : c≤1) :
    let A := (2:ℝ)^D
    let N := Fintype.card (PatternIndex r)
    let n := (gridIndexCount B q D r m:ℝ)
    let m₀ := ⌊c*N/((r+1:ℕ):ℝ)^2⌋₊
    W≤ n ∧ n≤2*W*A*q*B ∧ (1/10:ℝ)*A*q*B*m₀≤ n := by
  intro A N n m₀
  let mass := ((2*∑ x, m x:ℕ):ℝ)
  have hn : n= A*q*B*mass := by
    dsimp only [n,A,mass]
    rw [gridIndexCount_eq]
    push_cast <;> rfl
  have hq' : (1:ℝ)≤ q := by exact_mod_cast hq
  have hB' : (1:ℝ)≤ B := by exact_mod_cast hB
  have hA : 1≤ A := one_le_pow₀ (by norm_num)
  have hmul := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hq') hB'
  have hpositive : 0≤ mass := Nat.cast_nonneg _
  have hm' : N ≤ ∑ x, m x := by
    simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using
      (sum_le_sum (s:=univ) (fun x _ => hm x) : (∑ _ : PatternIndex r, 1)≤∑ x, m x)
  have hdm : (1:ℝ) ≤ ((r+1:ℕ):ℝ)^2 := one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 r)
  have hmcut : (m₀:ℝ) ≤ N := (Nat.floor_le (by positivity)).trans
    ((div_le_self (by positivity) hdm).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg (α:=ℝ) N)))
  have hmassN : (N:ℝ)≤ mass := by
    dsimp only [mass]
    exact_mod_cast (show N≤2*∑ x, m x by omega)
  rw [hn]
  refine ⟨hWl.trans (le_mul_of_one_le_left hpositive hmul),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hWu (show 0≤ A*q*B by positivity)]
  · have h := mul_le_mul_of_nonneg_left (hmcut.trans hmassN) (show 0≤ A*q*B by positivity)
    nlinarith only [h,show 0≤ A*q*B*mass by positivity]
end CapacitatedCoresets
namespace CapacitatedCoresets
/-- The numerical budget used for the positive and negative selections in
the counting argument. The constant c belongs to the normalized hard pattern. -/
theorem grid_measure_budget {z : ℕ} {U L D d N A ε t u c C Ccopy n W q B : ℝ}
    (hU : 1≤ U) (hL : 1≤ L) (hD : 0≤ D) (hDl : D≤ U*L) (hd : 1≤ d) (hdl : d≤ U*L) (hN : 0< N)
    (hε : 0<ε) (ht : 0< t) (hu : 0< u) (hC : 0≤ C) (hcopy : 0≤ Ccopy)
    (hA : A≤2*Ccopy*(t*D)^z) (hN' : N≤(u/(ε*t*L^(z+20)))^2)
    (hW : 0≤ W) (hq : 0≤ q) (hB : 0≤ B) (hn : n≤2*W*A*q*B)
    (hmargin : (8*C)*(2*Ccopy*U^(z+3)*u) ≤ c/1024) :
    2*(C*ε*n*t^(1-(z:ℝ))*L^10) ≤ q*B*((W*((1/1024)/d))*(c/Real.sqrt (N*d^3)))/2 := by
  have hsig := grid_error_scale hU hL hD hDl hd hdl hN hε ht hu hcopy hA hN'
  have h₁ := (mul_le_mul_of_nonneg_left hsig (show 0≤8*C by positivity)).trans hmargin
  have he := mul_le_mul_of_nonneg_right h₁ (show 0≤ W*q*B by positivity)
  have hroot : 0< Real.sqrt (N*d^3) := by positivity
  have hd₀ := zero_lt_one.trans_le hd
  have hn' := mul_le_mul_of_nonneg_right hn
    (show 0≤4*C*ε*t^(1-(z:ℝ))*L^10*(Real.sqrt (N*d^3)*d) by positivity)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
  rw [show q*B*(W*((1/1024)/d)*(c/Real.sqrt (N*d^3))) = (c/1024*(W*q*B))/(Real.sqrt (N*d^3)*d) by ring]
  apply (le_div_iff₀ (mul_pos hroot hd₀)).2
  nlinarith only [hn',he]

theorem grid_amplitude {z : ℕ} {C F U c : ℝ} (hC : 0< C) (hF : 0< F) (hU : 0< U) (hc : 0< c) :
    ∃ u : ℝ, 0< u ∧ u≤1 ∧ (8*C)*(2*F*U^(z+3)*u) ≤ c/1024 := by
  let K := 16*C*F*U^(z+3)
  have hK : 0< K := by dsimp [K]; positivity
  let u := min 1 ((c/1024)/K)
  refine ⟨u,lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  have h := (le_div_iff₀ hK).mp (min_le_right 1 ((c/1024)/K))
  change u*K ≤ c/1024 at h
  dsimp only [K] at h
  linarith only [h]
end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
set_option maxHeartbeats 850000 in
/-- The entire parametric analysis of the large grid. All constants are
chosen before k, epsilon, t and the coreset, as in Sections 10.3 and 10.6. -/
theorem grid_parametric_analysis (hard : Lemma10_6Statement) (z : ℕ) (hz : 1≤ z)
    (interpolate : InterpolationAt ((z:ℝ)/2)) : Parametric10AnalysisAt z := by
  obtain ⟨cc,hcc,d₀,hpatt⟩ := hard
  let c := min cc 1
  have hc : 0< c := lt_min hcc zero_lt_one
  have hc₁ : c≤1 := min_le_right _ _
  obtain ⟨j₁,hfloor⟩ := projection_threshold_dimension c hc
  let j₀ := max d₀ j₁
  obtain ⟨S⟩ := grid_scale_constants z hz
  obtain ⟨C,hC,hcert⟩ := interpolate
  let α := (z:ℝ)/2
  let F := S.level^α
  let U := S.dimension
  let κ := S.neighborhood
  let Cfar := 100*((2:ℝ)^(z:ℝ)+300)
  let Cread := 5*measurementRateConstant α C S.level Cfar U κ
  have hU : 1≤ U := S.dimension_large
  have hU₀ := zero_lt_one.trans_le hU
  have hα : 0<α := by
    have h : (1:ℝ)≤ z := by exact_mod_cast hz
    dsimp [α]; linarith
  have hlev : 0< S.level := by linarith [S.level_large]
  have hF : 0< F := Real.rpow_pos_of_pos hlev _
  have hread : 0< Cread := by dsimp only [Cread,measurementRateConstant,Cfar]; positivity
  obtain ⟨u,hu,hu₁,hmargin⟩ := grid_amplitude (z:=z) hread hF hU₀ hc
  let κt := min S.precision (u/(2*4^j₀))
  refine ⟨c*u^2/(5120*U^2),κt,by positivity,lt_min S.precision_pos (by positivity),2*(z+20)+2,?_⟩
  intro k hk ε t he he₁ ht hadm
  let L := logScale k ε
  let q := gridRows k
  let B := gridColumns k t
  have hL := logScale_ge_one k (by omega) ε he (by linarith)
  have ht₀ : 0< t := by linarith
  have heL := grid_log_exp (k:=k) (by omega) he
  have hs := hadm.trans (min_le_left S.precision _)
  obtain ⟨hM,hMl,hres,D,hD,hA,hDl,hAu,hAl⟩ := S.dimensions (by omega : 1≤ k) ε t he he₁ ht hs
  let M := ⌈(1/log 2+1)*L⌉₊
  letI : NeZero M := ⟨Nat.ne_of_gt hM⟩
  letI : NeZero D := ⟨Nat.ne_of_gt hD⟩
  obtain ⟨j,hj,hN,hN',_,hdl⟩ := grid_pattern_size z j₀ ε t L u he ht hL heL hu hu₁ (hadm.trans (min_le_right _ _))
  let r := 2*j+1
  let d := r+1
  let N := Fintype.card (PatternIndex r)
  have heven : Even (r+1) := ⟨j+1,by dsimp [r]; omega⟩
  obtain ⟨w,hw,hh⟩ := hpatt r heven (by have h := (le_max_left d₀ j₁).trans hj; dsimp [r]; omega)
  have hard' := hh.mono (min_le_left cc 1)
  obtain ⟨W,hW,hWl,m,hm,hreal,hml,hmu⟩ := grid_reference_mass w hw ((k:ℝ)/ε)
  have hW₀ : (0:ℝ)< W := by exact_mod_cast hW
  have hN₀ : (0:ℝ)< N := by exact_mod_cast (Fintype.card_pos : 0< Fintype.card (PatternIndex r))
  have hNpow : (N:ℝ)=(2:ℝ)^(2*j+1) := by simp [N,pattern_card,r]
  have hd₁ : (1:ℝ)≤ d := by exact_mod_cast Nat.le_add_left 1 r
  have hdU : (d:ℝ)≤ U*L := hdl.trans (mul_le_mul_of_nonneg_right S.dimension_pattern (by linarith))
  have hlo : (N:ℝ)≤(u/(ε*t*L^(z+20)))^2 := hNpow ▸ hN
  have hhi : (u/(ε*t*L^(z+20)))^2 ≤ 4*N := hNpow ▸ hN'.le
  have hf := hfloor j ((le_max_right d₀ j₁).trans hj)
  change c*2^(2*j+1)/(2*(d:ℝ)^2) ≤ (⌊c*2^(2*j+1)/(d:ℝ)^2⌋₊:ℝ) at hf
  rw [← hNpow] at hf
  obtain ⟨hq,hB,hcent,hcol,hqr,hBr⟩ := grid_rows_columns k t hk ht
  let n := gridIndexCount B q D r m
  let η := gridNeighborhoodRadius D d M κ
  let ξ := section10PatternRadius d
  let τ := section10CircleRadius η ε
  have hκ : κ≤1/4 := by dsimp only [κ]; linarith [S.neighborhood_small]
  let G := section10GridGeometry (B:=B) (q:=q) (D:=D) (M:=M) m t ξ τ κ ht S.neighborhood_pos hκ
  obtain ⟨hξ,_,_,_,_,_,_,_,hτ,_,_,_⟩ := grid_small_radii (D:=D) (M:=M) (d:=d) κ ε S.neighborhood_pos S.neighborhood_small he
  have hn : G.input.card= n := gridInput_card (B:=B) (q:=q) (D:=D) (n+1) m t ξ τ ht hξ hτ
  have hsize := grid_index_estimates (D:=D) m hm W hml hmu hq hB c hc hc₁
  have hmeas := (S.estimates (r:=r) hz hk ε t he he₁ ht hs M hMl hres hDl hdU hA C hC hcert m hm).2
  have hbudget := grid_measure_budget hU hL (Nat.cast_nonneg D) hDl hd₁ hdU hN₀ he ht₀ hu hread.le hF.le
    hAu hlo hW₀.le (Nat.cast_nonneg q) (Nat.cast_nonneg B) hsize.2.1 hmargin
  have hrate := grid_parametric_rate (z:=z) (Nat.cast_nonneg k) he ht₀ hL hU₀ hc hu hAl hqr hBr hN₀ hhi
    (zero_lt_one.trans_le hd₁) hdU hf
  exact grid_counting_analysis (C:=Cread) m w hard' hreal G (fun _ _ _ => rfl) hn hW₀ hξ hτ hc
    (hWl.trans hsize.1) (hrate.trans hsize.2.2) hmeas hbudget hrate
end CapacitatedCoresets
namespace CapacitatedCoresets
/-- Lemma 10.4 for every admissible separation, with the rational pattern
and all interpolation estimates supplied by their kernel-checked proofs. -/
theorem lemma10_4 : Lemma10_4Statement := by
  apply lemma10_4_of_analysis
  intro z hz
  have hp : (0:ℝ)< z := by exact_mod_cast hz
  exact grid_parametric_analysis lemma10_6 z hz (lemma10_7 _ (by positivity))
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
end GridCountingProof

open GridCountingProof
open PriceCapacities.LowerBound

theorem solution (z : ℕ) (hz : 1 ≤ z) :
    ∃ κt : ℝ, 0 < κt ∧ ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ,
      ∀ k : ℕ, 4 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ t : ℝ, 2 ≤ t →
        ε * t * Real.log (Real.exp 1 * k / ε) ^ (z + 20) ≤ κt →
        ∃ (dim : ℕ) (P : Finset (EuclideanSpace ℝ (Fin dim))),
          (k : ℝ) / ε ≤ (P.card : ℝ) ∧
          ∀ Q : WeightedSet (EuclideanSpace ℝ (Fin dim)),
            IsCapacitatedCoreset k (z : ℝ) ε (unweighted P) Q →
              c * k * (ε ^ 2)⁻¹ * min (k : ℝ) (t ^ 2) * t ^ ((z : ℝ) - 2)
                  / Real.log (Real.exp 1 * k / ε) ^ L ≤ (size Q : ℝ) := by
  obtain ⟨c,κ,hc,hκ,L,H⟩ := CapacitatedCoresets.lemma10_4 z hz
  refine ⟨κ,hκ,c,hc,L,?_⟩
  intro k hk ε he he' t ht hp
  have hlog := CapacitatedCoresets.logScale_eq_paper k (by omega) ε he
  have H' := H k hk ε t he he' ht (by simpa only [hlog] using hp)
  simpa only [CapacitatedCoresets.logLower,CapacitatedCoresets.capacitatedParametricRate,hlog,
    Real.rpow_neg he.le, Real.rpow_two, mul_assoc] using CoresetTransfer.hardInstance H'
