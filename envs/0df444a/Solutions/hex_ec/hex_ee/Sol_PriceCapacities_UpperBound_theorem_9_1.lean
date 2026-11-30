-- Prove2me | solution 1 for PriceCapacities.UpperBound.theorem_9_1
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:47:09.283087+00:00
-- url     : https://prove2.me/submissions/efdc4772-9a0f-4339-a382-39f26975178e

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
import Theorems.hex_31.hex_67.Thm_PriceCapacities_UpperBound_Support_powers_of_family
import Theorems.hex_90.hex_6b.Thm_PriceCapacities_UpperBound_Support_lemma_9_4
import Theorems.hex_78.hex_63.Thm_PriceCapacities_UpperBound_lemma_9_5
import Theorems.hex_fb.hex_04.Thm_PriceCapacities_UpperBound_Support_lemma_4_2
set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace CapCoreset
export PriceCapacities.UpperBound.Support (powers_of_family)
end CapCoreset
namespace CapCoreset
export PriceCapacities.UpperBound.Support (lemma_9_4)
end CapCoreset
namespace CapCoreset
export PriceCapacities.UpperBound (lemma_9_5)
end CapCoreset
namespace CapCoreset
export PriceCapacities.UpperBound.Support (lemma_4_2)
end CapCoreset
namespace CapCoreset.RefClustering

theorem selected_spec {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k]
    {P : WSet X} {αref : ℝ} (A : RefClustering k z P αref) (j : Fin A.κ) :
    (∀ s, 0 ≤ A.t j s) ∧ (∀ s, IsBalancedPair (A.part j) (A.rz j)
        (wsum (A.part j) (A.rz j) / mass (A.part j)) (A.B j s)) ∧
      ∑ s, A.t j s = mass (A.part j) ∧
      ∑ s, (A.t j s / mass (A.part j)) • A.B j s = (mass (A.part j))⁻¹ • A.part j := by
  change IsDecomposition (A.part j) (A.rz j) (A.selected j)
  apply Classical.epsilon_spec
  obtain ⟨l, t, B, h⟩ := lemma_4_2 (A.part j) (A.nonneg j) (A.mass_pos j) (A.rz j)
  exact ⟨⟨l, t, B⟩, h⟩

end CapCoreset.RefClustering
section
namespace CapCoreset

open Finset

variable {X : Type*} {ι : Type*} [Fintype ι]

section wsum

lemma wsum_eq_sum_of_subset (W : WSet X) (f : X → ℝ) {s : Finset X}
    (hs : W.support ⊆ s) : wsum W f = ∑ x ∈ s, W x * f x := by
  unfold wsum
  apply Finset.sum_subset hs
  intro x _ hx
  simp [Finsupp.notMem_support_iff.mp hx]

@[simp] lemma wsum_zero (f : X → ℝ) : wsum (0 : WSet X) f = 0 := by simp [wsum]

lemma wsum_add (W₁ W₂ : WSet X) (f : X → ℝ) :
    wsum (W₁ + W₂) f = wsum W₁ f + wsum W₂ f := by
  classical
  have h1 := wsum_eq_sum_of_subset (W₁ + W₂) f
    (s := W₁.support ∪ W₂.support) Finsupp.support_add
  have h2 := wsum_eq_sum_of_subset W₁ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_left
  have h3 := wsum_eq_sum_of_subset W₂ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_right
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [add_mul]

lemma wsum_smul (a : ℝ) (W : WSet X) (f : X → ℝ) :
    wsum (a • W) f = a * wsum W f := by
  classical
  rw [wsum_eq_sum_of_subset (a • W) f (s := W.support) Finsupp.support_smul, wsum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_assoc]

lemma wsum_finset_sum {α : Type*} (s : Finset α) (W : α → WSet X) (f : X → ℝ) :
    wsum (∑ a ∈ s, W a) f = ∑ a ∈ s, wsum (W a) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wsum_add, ih]

lemma mass_smul (a : ℝ) (W : WSet X) : mass (a • W) = a * mass W := wsum_smul _ _ _

end wsum

lemma wsum_fadd (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x + g x) = wsum W f + wsum W g := by
  simp [wsum, mul_add, Finset.sum_add_distrib]

lemma wsum_fsub (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x - g x) = wsum W f - wsum W g := by
  simp [wsum, mul_sub, Finset.sum_sub_distrib]

lemma wsum_fsmul (W : WSet X) (c : ℝ) (f : X → ℝ) :
    wsum W (fun x => c * f x) = c * wsum W f := by
  simp [wsum, Finset.mul_sum, mul_left_comm]

lemma wsum_const (W : WSet X) (c : ℝ) : wsum W (fun _ => c) = c * mass W := by
  simp [wsum, mass, Finset.mul_sum, mul_comm]

lemma wsum_mono {W : WSet X} (hW : IsNonneg W) {f g : X → ℝ}
    (hfg : ∀ x ∈ W.support, f x ≤ g x) : wsum W f ≤ wsum W g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hfg x hx) (hW x)

lemma wsum_nonneg {W : WSet X} (hW : IsNonneg W) {f : X → ℝ}
    (hf : ∀ x ∈ W.support, 0 ≤ f x) : 0 ≤ wsum W f :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hW x) (hf x hx)

lemma mass_eq_sum (W : WSet X) : mass W = ∑ x ∈ W.support, W x := by
  simp [mass, wsum]

lemma mass_nonneg {W : WSet X} (hW : IsNonneg W) : 0 ≤ mass W :=
  wsum_nonneg hW fun _ _ => zero_le_one

variable [Nonempty ι]

noncomputable def dualObj (W : WSet X) (D : X → ι → ℝ) (h β : ι → ℝ) : ℝ :=
  wsum W (dualF D β) - ∑ i, h i * β i

lemma mem_tight {D : X → ι → ℝ} {β : ι → ℝ} {x : X} {i : ι} :
    i ∈ tight D β x ↔ D x i + β i = dualF D β x := by
  classical simp [tight]

lemma dualF_le (D : X → ι → ℝ) (β : ι → ℝ) (x : X) (i : ι) :
    dualF D β x ≤ D x i + β i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_assignL (D : X → ι → ℝ) (β : ι → ℝ) (x : X) :
    ∃ i ∈ tight D β x, assignL D β x = D x i := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' (tight_nonempty D β x) fun i => D x i
  exact ⟨i, hi, h⟩

lemma assignL_nonneg {D : X → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i) (β : ι → ℝ) (x : X) :
    0 ≤ assignL D β x := by
  obtain ⟨i, -, h⟩ := exists_assignL D β x
  rw [h]; exact hD x i

end CapCoreset
end

section
namespace CapCoreset

open Finset
open scoped Pointwise

variable {X : Type*} {ι : Type*} [Fintype ι]

section feasibility

lemma eq_zero_of_mass_eq_zero {W : WSet X} (hW : IsNonneg W) (hm : mass W = 0) (x : X) :
    W x = 0 := by
  by_cases hx : x ∈ W.support
  · rw [mass_eq_sum] at hm
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hW y).mp hm x hx
  · exact Finsupp.notMem_support_iff.mp hx

lemma exists_assignment {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h) :
    ∃ a, IsAssignment W h a := by
  refine ⟨fun x i => W x * h i / mass W, ?_, ?_, ?_⟩
  · intro x i; exact div_nonneg (mul_nonneg (hW x) (hh.1 i)) (mass_nonneg hW)
  · intro x
    by_cases hm : mass W = 0
    · simp [eq_zero_of_mass_eq_zero hW hm x]
    · rw [← Finset.sum_div, ← Finset.mul_sum, hh.2]; field_simp
  · intro i
    by_cases hm : mass W = 0
    · have : h i = 0 := by
        have := Finset.single_le_sum (fun j _ => hh.1 j) (Finset.mem_univ i)
        rw [hh.2, hm] at this
        exact le_antisymm this (hh.1 i)
      simp [this]
    · rw [← Finset.sum_div, ← Finset.sum_mul, ← mass_eq_sum]; field_simp

end feasibility

section weak

variable [Nonempty ι]

lemma assignCost_sub_dualObj {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ}
    (ha : IsAssignment W h a) (D : X → ι → ℝ) (β : ι → ℝ) :
    assignCost W D a - dualObj W D h β =
      ∑ x ∈ W.support, ∑ i, a x i * (D x i + β i - dualF D β x) := by
  have h1 : wsum W (dualF D β) = ∑ x ∈ W.support, ∑ i, a x i * dualF D β x := by
    unfold wsum; refine sum_congr rfl fun x _ => ?_; rw [← ha.row x, Finset.sum_mul]
  have h2 : ∑ i, h i * β i = ∑ x ∈ W.support, ∑ i, a x i * β i := by
    rw [Finset.sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [← ha.col i, Finset.sum_mul]
  unfold dualObj assignCost
  rw [h1, h2]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

lemma weak_duality {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ}
    (ha : IsAssignment W h a) (D : X → ι → ℝ) (β : ι → ℝ) :
    dualObj W D h β ≤ assignCost W D a := by
  have := assignCost_sub_dualObj ha D β
  have hnn : 0 ≤ ∑ x ∈ W.support, ∑ i, a x i * (D x i + β i - dualF D β x) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (ha.nonneg x i) (by linarith [dualF_le D β x i])
  linarith

lemma capCost_bddBelow (W : WSet X) (D : X → ι → ℝ) (h : ι → ℝ) :
    BddBelow (assignCost W D '' {a | IsAssignment W h a}) :=
  ⟨dualObj W D h 0, by rintro _ ⟨a, ha, rfl⟩; exact weak_duality ha D 0⟩

lemma capCost_le {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ} (ha : IsAssignment W h a)
    (D : X → ι → ℝ) : capCost W D h ≤ assignCost W D a :=
  csInf_le (capCost_bddBelow W D h) ⟨a, ha, rfl⟩

lemma dualObj_le_capCost {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : X → ι → ℝ) (β : ι → ℝ) : dualObj W D h β ≤ capCost W D h := by
  obtain ⟨a, ha⟩ := exists_assignment hW hh
  exact le_csInf ⟨_, a, ha, rfl⟩ (by rintro _ ⟨a', ha', rfl⟩; exact weak_duality ha' D β)

end weak

section primal

def restrictSet (W : WSet X) (h : ι → ℝ) : Set (W.support → ι → ℝ) :=
  {b | (∀ x i, 0 ≤ b x i) ∧ (∀ x, ∑ i, b x i = W x) ∧ (∀ i, ∑ x, b x i = h i)}

open Classical in

noncomputable def extendZero (W : WSet X) (b : W.support → ι → ℝ) : X → ι → ℝ :=
  fun x i => if hx : x ∈ W.support then b ⟨x, hx⟩ i else 0

lemma isAssignment_extendZero {W : WSet X} {h : ι → ℝ} {b : W.support → ι → ℝ}
    (hb : b ∈ restrictSet W h) : IsAssignment W h (extendZero W b) := by
  obtain ⟨h0, h1, h2⟩ := hb
  refine ⟨fun x i => ?_, fun x => ?_, fun i => ?_⟩
  · unfold extendZero
    by_cases hx : x ∈ W.support
    · rw [dif_pos hx]; exact h0 _ _
    · rw [dif_neg hx]
  · unfold extendZero
    by_cases hx : x ∈ W.support
    · simp only [dif_pos hx]; exact h1 ⟨x, hx⟩
    · simp only [dif_neg hx, Finset.sum_const_zero]
      exact (Finsupp.notMem_support_iff.mp hx).symm
  · rw [← h2 i, ← Finset.sum_coe_sort W.support]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [extendZero, dif_pos x.2]

lemma assignCost_extendZero (W : WSet X) (D : X → ι → ℝ) (b : W.support → ι → ℝ) :
    assignCost W D (extendZero W b) = ∑ x : W.support, ∑ i, b x i * D x i := by
  unfold assignCost
  rw [← Finset.sum_coe_sort W.support]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [extendZero, dif_pos x.2]

lemma restrict_mem {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ} (ha : IsAssignment W h a) :
    (fun (x : W.support) i => a x i) ∈ restrictSet W h := by
  refine ⟨fun x i => ha.nonneg x i, fun x => ha.row x, fun i => ?_⟩
  rw [← ha.col i, ← Finset.sum_coe_sort W.support]

lemma isCompact_restrictSet {W : WSet X} (hW : IsNonneg W) (h : ι → ℝ) :
    IsCompact (restrictSet W h) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have c1 : IsClosed {b : W.support → ι → ℝ | ∀ x i, 0 ≤ b x i} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun i =>
        isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply x))
    have c2 : IsClosed {b : W.support → ι → ℝ | ∀ x, ∑ i, b x i = W x} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_eq
        (continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply x))
        continuous_const
    have c3 : IsClosed {b : W.support → ι → ℝ | ∀ i, ∑ x, b x i = h i} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_eq
        (continuous_finsetSum _ fun x _ => (continuous_apply i).comp (continuous_apply x))
        continuous_const
    exact c1.inter (c2.inter c3)
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨mass W, fun b hb => ?_⟩
    obtain ⟨h0, h1, -⟩ := hb
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (mass_nonneg hW)).mpr fun x => ?_
    refine (pi_norm_le_iff_of_nonneg (mass_nonneg hW)).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x i)]
    calc b x i ≤ ∑ j, b x j := Finset.single_le_sum (fun j _ => h0 x j) (Finset.mem_univ i)
      _ = W x := h1 x
      _ ≤ mass W := by
        rw [mass_eq_sum]
        exact Finset.single_le_sum (fun y _ => hW y) x.2

theorem exists_optimal_assignment {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ}
    (hh : IsLoad W h) (D : X → ι → ℝ) :
    ∃ a, IsAssignment W h a ∧ ∀ a', IsAssignment W h a' →
      assignCost W D a ≤ assignCost W D a' := by
  obtain ⟨a0, ha0⟩ := exists_assignment hW hh
  have hne : (restrictSet W h).Nonempty := ⟨_, restrict_mem ha0⟩
  have hcont : Continuous fun (b : W.support → ι → ℝ) => ∑ x : W.support, ∑ i, b x i * D x i :=
    by fun_prop
  obtain ⟨b, hb, hmin⟩ := (isCompact_restrictSet hW h).exists_isMinOn hne hcont.continuousOn
  refine ⟨extendZero W b, isAssignment_extendZero hb, fun a' ha' => ?_⟩
  rw [assignCost_extendZero]
  have := hmin (restrict_mem ha')
  simp only [Set.mem_setOf_eq] at this
  refine this.trans (le_of_eq ?_)
  unfold assignCost
  rw [← Finset.sum_coe_sort W.support]

theorem capCost_attained {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ}
    (hh : IsLoad W h) (D : X → ι → ℝ) [Nonempty ι] :
    ∃ a, IsAssignment W h a ∧ assignCost W D a = capCost W D h := by
  obtain ⟨a, ha, hmin⟩ := exists_optimal_assignment hW hh D
  refine ⟨a, ha, le_antisymm ?_ (capCost_le ha D)⟩
  exact le_csInf ⟨_, a, ha, rfl⟩ (by rintro _ ⟨a', ha', rfl⟩; exact hmin a' ha')

end primal

section strong

variable [Nonempty ι]

noncomputable def phiMap (W : WSet X) (D : X → ι → ℝ) :
    (W.support → ι → ℝ) →ₗ[ℝ] (W.support → ℝ) × (ι → ℝ) × ℝ where
  toFun b := (fun x => ∑ i, b x i, fun i => ∑ x, b x i, ∑ x, ∑ i, b x i * D x i)
  map_add' b c := by
    ext <;> simp [Finset.sum_add_distrib, add_mul]
  map_smul' r b := by
    ext <;> simp [Finset.mul_sum, mul_assoc]

lemma linear_decomp {σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (f : ((σ → ℝ) × (ι → ℝ) × ℝ) →ₗ[ℝ] ℝ) (r : σ → ℝ) (c : ι → ℝ) (s : ℝ) :
    f (r, c, s) = ∑ x, r x * f (Pi.single x 1, 0, 0) + ∑ i, c i * f (0, Pi.single i 1, 0) +
      s * f (0, 0, 1) := by
  have : ((r, c, s) : (σ → ℝ) × (ι → ℝ) × ℝ) =
      ∑ x, r x • ((Pi.single x 1 : σ → ℝ), (0 : ι → ℝ), (0 : ℝ)) +
      ∑ i, c i • ((0 : σ → ℝ), (Pi.single i 1 : ι → ℝ), (0 : ℝ)) +
      s • ((0 : σ → ℝ), (0 : ι → ℝ), (1 : ℝ)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

theorem exists_dual_near {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : X → ι → ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ β, capCost W D h - δ < dualObj W D h β := by
  classical
  by_cases hm : mass W = 0
  · refine ⟨0, ?_⟩
    have hW0 : W = 0 := Finsupp.ext fun x => eq_zero_of_mass_eq_zero hW hm x
    obtain ⟨a, ha⟩ := exists_assignment hW hh
    have h1 : capCost W D h ≤ 0 := by
      calc capCost W D h ≤ assignCost W D a := capCost_le ha D
        _ = 0 := by simp [assignCost, hW0]
    have h2 : dualObj W D h 0 = 0 := by simp [dualObj, hW0]
    linarith
  have hmpos : 0 < mass W := lt_of_le_of_ne (mass_nonneg hW) (Ne.symm hm)
  set V := capCost W D h with hV
  set m := mass W with hmdef
  let Φ := phiMap W D
  let A0 : Set (W.support → ι → ℝ) := {b | (∀ x i, 0 ≤ b x i) ∧ ∑ x, ∑ i, b x i = m}
  let R : Set ((W.support → ℝ) × (ι → ℝ) × ℝ) := {p | p.1 = 0 ∧ p.2.1 = 0 ∧ 0 ≤ p.2.2}
  let K := Φ '' A0 + R
  let p : (W.support → ℝ) × (ι → ℝ) × ℝ := (fun x => W x, h, V - δ)
  have hA0c : IsCompact A0 := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have c1 : IsClosed {b : W.support → ι → ℝ | ∀ x i, 0 ≤ b x i} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun x => isClosed_iInter fun i =>
          isClosed_le continuous_const (by fun_prop)
      have c2 : IsClosed {b : W.support → ι → ℝ | ∑ x, ∑ i, b x i = m} :=
        isClosed_eq (by fun_prop) continuous_const
      exact c1.inter c2
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨m, fun b hb => ?_⟩
      obtain ⟨h0, h1⟩ := hb
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg hmpos.le).mpr fun x => ?_
      refine (pi_norm_le_iff_of_nonneg hmpos.le).mpr fun i => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x i), ← h1]
      calc b x i ≤ ∑ j, b x j := Finset.single_le_sum (fun j _ => h0 x j) (Finset.mem_univ i)
        _ ≤ ∑ y, ∑ j, b y j := Finset.single_le_sum (f := fun y => ∑ j, b y j)
            (fun y _ => Finset.sum_nonneg fun j _ => h0 y j) (Finset.mem_univ x)
  have hA0conv : Convex ℝ A0 := by
    intro b hb c hc s t hs ht hst
    refine ⟨fun x i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs (hb.1 x i)) (mul_nonneg ht (hc.1 x i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hb.2, hc.2]
      rw [← add_mul, hst, one_mul]
  have hRc : IsClosed R := by
    have e1 : IsClosed {p : (W.support → ℝ) × (ι → ℝ) × ℝ | p.1 = 0} :=
      isClosed_eq continuous_fst continuous_const
    have e2 : IsClosed {p : (W.support → ℝ) × (ι → ℝ) × ℝ | p.2.1 = 0} :=
      isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
    have e3 : IsClosed {p : (W.support → ℝ) × (ι → ℝ) × ℝ | 0 ≤ p.2.2} :=
      isClosed_le continuous_const (continuous_snd.comp continuous_snd)
    exact e1.inter (e2.inter e3)
  have hRconv : Convex ℝ R := by
    rintro ⟨a1, b1, c1⟩ ⟨ha1, hb1, hc1⟩ ⟨a2, b2, c2⟩ ⟨ha2, hb2, hc2⟩ s t hs ht _
    simp only at ha1 hb1 hc1 ha2 hb2 hc2
    subst ha1 hb1 ha2 hb2
    refine ⟨by simp, by simp, ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    positivity
  have hΦc : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hKc : IsClosed K := IsClosed.add_left_of_isCompact hRc (hA0c.image hΦc)
  have hKconv : Convex ℝ K := (hA0conv.linear_image Φ).add hRconv
  have hpK : p ∉ K := by
    rintro ⟨q, ⟨b, hb, rfl⟩, r, hr, hpq⟩
    obtain ⟨r1, r2, r3⟩ := r
    obtain ⟨hr1, hr2, hr3⟩ := hr
    simp only at hr1 hr2 hr3
    subst hr1 hr2
    simp only [Φ, phiMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero, p,
      Prod.mk.injEq] at hpq
    obtain ⟨hrow, hcol, hcost⟩ := hpq
    have hb' : b ∈ restrictSet W h :=
      ⟨hb.1, fun x => congrFun hrow x, fun i => congrFun hcol i⟩
    have := capCost_le (isAssignment_extendZero hb') D
    rw [assignCost_extendZero] at this
    linarith
  obtain ⟨f, u, hfp, hfK⟩ := geometric_hahn_banach_point_closed hKconv hKc hpK
  set U : W.support → ℝ := fun x => f (Pi.single x 1, 0, 0) with hU
  set Wt : ι → ℝ := fun i => f (0, Pi.single i 1, 0) with hWt
  set lam := f (0, 0, 1) with hlam
  have hdec : ∀ r c s, f (r, c, s) = ∑ x, r x * U x + ∑ i, c i * Wt i + s * lam :=
    fun r c s => linear_decomp f.toLinearMap r c s
  have hΦ : ∀ b s, f (Φ b + (0, 0, s)) =
      ∑ x, ∑ i, b x i * (U x + Wt i + lam * D x i) + s * lam := by
    intro b s
    simp only [Φ, phiMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero]
    rw [hdec]
    have e1 : ∑ x, (∑ i, b x i) * U x = ∑ x, ∑ i, b x i * U x := by
      simp [Finset.sum_mul]
    have e2 : ∑ i, (∑ x, b x i) * Wt i = ∑ x, ∑ i, b x i * Wt i := by
      rw [Finset.sum_comm]; simp [Finset.sum_mul]
    have e3 : (∑ x, ∑ i, b x i * D x i + s) * lam =
        ∑ x, ∑ i, b x i * (lam * D x i) + s * lam := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have hmemK : ∀ b ∈ A0, ∀ s : ℝ, 0 ≤ s → Φ b + (0, 0, s) ∈ K := fun b hb s hs =>
    ⟨Φ b, ⟨b, hb, rfl⟩, (0, 0, s), ⟨rfl, rfl, hs⟩, rfl⟩

  let vert : W.support → ι → (W.support → ι → ℝ) := fun x i y j =>
    if y = x then (if j = i then m else 0) else 0
  have hvertA : ∀ x i, vert x i ∈ A0 := by
    intro x i
    refine ⟨fun y j => ?_, ?_⟩
    · simp only [vert]; split_ifs <;> first | exact hmpos.le | exact le_rfl
    · simp [vert]
  have hvert : ∀ x i, u < m * (U x + Wt i + lam * D x i) := by
    intro x i
    have := hfK _ (hmemK _ (hvertA x i) 0 le_rfl)
    rw [hΦ] at this
    simpa [vert, ite_mul] using this
  have hfp' : f p = ∑ x : W.support, W x * U x + ∑ i, h i * Wt i + (V - δ) * lam := hdec _ _ _

  have hlam0 : 0 ≤ lam := by
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    obtain ⟨x0⟩ : Nonempty W.support := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      apply hm
      rw [hmdef, mass_eq_sum, ← Finset.sum_coe_sort W.support]
      exact Finset.sum_of_isEmpty _
    obtain ⟨i0⟩ := ‹Nonempty ι›
    set c0 := ∑ x, ∑ i, vert x0 i0 x i * (U x + Wt i + lam * D x i)
    have hs : 0 ≤ (|c0| + |u| + 1) / (-lam) := by
      apply div_nonneg (by positivity) (by linarith)
    have := hfK _ (hmemK _ (hvertA x0 i0) _ hs)
    rw [hΦ] at this
    have e : (|c0| + |u| + 1) / (-lam) * lam = -(|c0| + |u| + 1) := by
      have hl : lam ≠ 0 := hneg.ne
      rw [div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self hl, mul_neg, mul_one]
    rw [e] at this
    linarith [le_abs_self c0, neg_abs_le u]

  obtain ⟨a0, ha0⟩ := exists_assignment hW hh
  have hb0 := restrict_mem ha0
  set b0 : W.support → ι → ℝ := fun x i => a0 x i
  have hsumW : ∑ x : W.support, W x = m := by
    rw [hmdef, mass_eq_sum, ← Finset.sum_coe_sort W.support]
  have hb0A : b0 ∈ A0 := by
    refine ⟨hb0.1, ?_⟩
    simp only [b0]
    rw [← hsumW]
    exact Finset.sum_congr rfl fun x _ => hb0.2.1 x
  have hrowcol : ∑ x, ∑ i, b0 x i * (U x + Wt i) =
      ∑ x : W.support, W x * U x + ∑ i, h i * Wt i := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hb0.2.1 x]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hb0.2.2 i]
  rcases hlam0.lt_or_eq with hlpos | hlzero
  ·
    refine ⟨fun i => Wt i / lam, ?_⟩
    have hf : ∀ x : W.support, (u / m - U x) / lam ≤ dualF D (fun i => Wt i / lam) x := by
      intro x
      apply Finset.le_inf'
      intro i _
      have h1 := hvert x i
      rw [div_le_iff₀ hlpos, add_mul, div_mul_cancel₀ _ hlpos.ne']
      have h2 : u / m < U x + Wt i + lam * D x i := by rwa [div_lt_iff₀ hmpos, mul_comm]
      nlinarith
    have hws : (u - ∑ x : W.support, W x * U x) / lam ≤ wsum W (dualF D fun i => Wt i / lam) := by
      unfold wsum
      rw [← Finset.sum_coe_sort W.support]
      calc (u - ∑ x : W.support, W x * U x) / lam
          = ∑ x : W.support, W x * ((u / m - U x) / lam) := by
            have e : ∀ x : W.support, W x * ((u / m - U x) / lam) =
                (u / m / lam) * W x - (W x * U x) / lam := fun x => by ring
            simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, hsumW]
            field_simp
        _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) (hW x)
    unfold dualObj
    have hhb : ∑ i, h i * (Wt i / lam) = (∑ i, h i * Wt i) / lam := by
      rw [Finset.sum_div]; simp [mul_div_assoc]
    rw [hhb]
    have key : V - δ < (u - ∑ x : W.support, W x * U x - ∑ i, h i * Wt i) / lam := by
      rw [lt_div_iff₀ hlpos]; linarith
    have : (u - ∑ x : W.support, W x * U x - ∑ i, h i * Wt i) / lam =
        (u - ∑ x : W.support, W x * U x) / lam - (∑ i, h i * Wt i) / lam := by ring
    linarith
  ·
    exfalso
    have hfb := hΦ b0 0
    rw [← hlzero] at hvert hfp'
    have hlow : u ≤ ∑ x, ∑ i, b0 x i * (U x + Wt i) := by
      have : ∑ x, ∑ i, b0 x i * (u / m) ≤ ∑ x, ∑ i, b0 x i * (U x + Wt i) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            (by have := hvert x i; rw [div_le_iff₀ hmpos]; simp at this; linarith)
            (hb0.1 x i)
      calc u = ∑ x, ∑ i, b0 x i * (u / m) := by
              simp only [← Finset.sum_mul, hb0A.2]; field_simp
        _ ≤ _ := this
    rw [hrowcol] at hlow
    simp only [mul_zero, add_zero] at hfp'
    linarith

theorem exists_dual_optimal {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : X → ι → ℝ) : ∃ β, dualObj W D h β = capCost W D h := by
  classical
  set B : ℝ := 2 * ∑ x ∈ W.support, ∑ i, |D x i| with hB
  have hB0 : 0 ≤ B := by
    rw [hB]; exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hDB : ∀ x ∈ W.support, ∀ i j, D x j - D x i ≤ B := by
    intro x hx i j
    have hsx : ∀ l, |D x l| ≤ ∑ x ∈ W.support, ∑ i, |D x i| := fun l =>
      (Finset.single_le_sum (f := fun l => |D x l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans
        (Finset.single_le_sum (f := fun x => ∑ i, |D x i|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx)
    have := hsx i; have := hsx j
    linarith [le_abs_self (D x j), neg_abs_le (D x i)]

  have hclamp : ∀ β : ι → ℝ, ∃ β' ∈ Set.Icc (0 : ι → ℝ) (fun _ => B),
      dualObj W D h β ≤ dualObj W D h β' := by
    intro β
    set m := Finset.univ.inf' Finset.univ_nonempty β with hm
    obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι)) β
    have hβm : ∀ i, m ≤ β i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
    refine ⟨fun i => min (β i) (m + B) - m, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp only [Pi.zero_apply, sub_nonneg]; exact le_min (hβm i) (by linarith)
    · simp only; linarith [min_le_right (β i) (m + B)]
    · have hf : ∀ x ∈ W.support,
          dualF D (fun i => min (β i) (m + B) - m) x = dualF D β x - m := by
        intro x hx
        apply le_antisymm
        · obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
            (fun i => D x i + β i)
          calc dualF D (fun i => min (β i) (m + B) - m) x
              ≤ D x i0 + (min (β i0) (m + B) - m) := dualF_le _ _ x i0
            _ ≤ D x i0 + β i0 - m := by linarith [min_le_left (β i0) (m + B)]
            _ = dualF D β x - m := by rw [dualF, hi0]
        · apply Finset.le_inf'
          intro i _
          show dualF D β x - m ≤ D x i + (min (β i) (m + B) - m)
          rcases le_total (β i) (m + B) with hle | hle
          · rw [min_eq_left hle]; linarith [dualF_le D β x i]
          · rw [min_eq_right hle]
            have := dualF_le D β x j0
            have := hDB x hx i j0
            rw [← hj0] at *
            linarith
      unfold dualObj
      have hw : wsum W (dualF D fun i => min (β i) (m + B) - m) =
          wsum W (dualF D β) - m * mass W := by
        rw [← wsum_const, ← wsum_fsub]
        exact Finset.sum_congr rfl fun x hx => by rw [hf x hx]
      have hs : ∑ i, h i * (min (β i) (m + B) - m) ≤ ∑ i, h i * β i - m * mass W := by
        rw [← hh.2, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ => by
          have := min_le_left (β i) (m + B)
          nlinarith [hh.1 i]
      rw [hw]; linarith
  have hcont : Continuous fun β => dualObj W D h β := by
    unfold dualObj wsum dualF
    refine Continuous.sub (continuous_finsetSum _ fun x _ => continuous_const.mul ?_)
      (by fun_prop)
    exact Continuous.finset_inf'_apply _ fun i _ => by fun_prop
  obtain ⟨βs, hβs, hmax⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => B)).exists_isMaxOn
    ⟨0, le_rfl, fun _ => hB0⟩ hcont.continuousOn
  refine ⟨βs, le_antisymm (dualObj_le_capCost hW hh D βs) ?_⟩
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨β, hβ⟩ := exists_dual_near hW hh D hδ
  obtain ⟨β', hβ', hle⟩ := hclamp β
  have := hmax hβ'
  simp only [Set.mem_setOf_eq] at this
  linarith

end strong

end CapCoreset
end

section
namespace CapCoreset

open Finset

theorem lemma_9_2 {X : Type*} [PseudoMetricSpace X] (z : ℕ) (hz : 1 ≤ z) {η : ℝ}
    (hη0 : 0 < η) (hη : η < 1 / 2) (x a c : X) :
    |modCost η z x a c - dist x c ^ z| ≤ z * 2 ^ z * η * dist x c ^ z ∧
      |modCost η z x a c - dist a c ^ z| * η ^ (z - 1) ≤ z * 2 ^ z * dist x a ^ z := by
  set r := dist x a with hr
  set d := dist x c with hd
  set A := dist a c with hA
  have hr0 : 0 ≤ r := dist_nonneg
  have hd0 : 0 ≤ d := dist_nonneg
  have hA0 : 0 ≤ A := dist_nonneg
  have hdA : |d - A| ≤ r := by
    rw [abs_le]; constructor
    · have := dist_triangle a x c; rw [dist_comm a x] at this; linarith
    · have := dist_triangle x a c; linarith
  have hz0 : z ≠ 0 := by omega
  have key := abs_pow_sub_pow_le d A z
  rw [abs_of_nonneg hd0, abs_of_nonneg hA0] at key
  have hzpos : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  unfold modCost
  rw [← hr, ← hd, ← hA]
  split_ifs with h
  ·
    refine ⟨by simp; positivity, ?_⟩
    have hηA : η * A ≤ r := by
      rw [← mul_pow] at h
      exact (pow_le_pow_iff_left₀ (by positivity) hr0 hz0).mp h
    have hmax : η * max d A ≤ 2 * r := by
      rcases le_total d A with h1 | h1
      · rw [max_eq_right h1]; nlinarith
      · rw [max_eq_left h1]
        have : d ≤ r + A := by have := (abs_le.mp hdA).2; linarith
        nlinarith
    have hpow : (η * max d A) ^ (z - 1) ≤ (2 * r) ^ (z - 1) :=
      pow_le_pow_left₀ (by positivity) hmax _
    calc |d ^ z - A ^ z| * η ^ (z - 1)
        ≤ |d - A| * z * max d A ^ (z - 1) * η ^ (z - 1) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = |d - A| * z * (η * max d A) ^ (z - 1) := by rw [mul_pow]; ring
      _ ≤ r * z * (2 * r) ^ (z - 1) := by
          gcongr
      _ = z * 2 ^ (z - 1) * r ^ z := by
          rw [mul_pow]
          have : r * r ^ (z - 1) = r ^ z := by rw [← pow_succ', Nat.sub_add_cancel hz]
          rw [← this]; ring
      _ ≤ z * 2 ^ z * r ^ z := by
          gcongr
          · norm_num
          · omega
  ·
    refine ⟨?_, by simp; positivity⟩
    push Not at h
    have hrA : r < η * A := by
      rw [← mul_pow] at h
      exact (pow_lt_pow_iff_left₀ hr0 (by positivity) hz0).mp h
    have hA2 : A ≤ 2 * d := by
      have : A - d ≤ r := by have := (abs_le.mp hdA).1; linarith
      nlinarith
    have hmax : max d A ≤ 2 * d := max_le (by linarith) hA2
    rw [abs_sub_comm]
    calc |d ^ z - A ^ z| ≤ |d - A| * z * max d A ^ (z - 1) := key
      _ ≤ (η * (2 * d)) * z * (2 * d) ^ (z - 1) := by
          gcongr
          · exact hdA.trans (hrA.le.trans (by nlinarith))
      _ = z * 2 ^ z * η * d ^ z := by
          have e : (2 * d) * (2 * d) ^ (z - 1) = (2 * d) ^ z := by
            rw [← pow_succ', Nat.sub_add_cancel hz]
          calc η * (2 * d) * z * (2 * d) ^ (z - 1) = z * η * ((2 * d) * (2 * d) ^ (z - 1)) :=
                by ring
            _ = z * η * (2 * d) ^ z := by rw [e]
            _ = z * 2 ^ z * η * d ^ z := by rw [mul_pow]; ring

lemma young_nat {s D μ : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D) (hμ : 0 < μ) (n : ℕ) :
    s * D ^ n ≤ μ ^ n * s ^ (n + 1) + μ⁻¹ * D ^ (n + 1) := by
  have h1 : 0 ≤ μ ^ n * s ^ (n + 1) := by positivity
  have h2 : 0 ≤ μ⁻¹ * D ^ (n + 1) := by positivity
  rcases le_total (μ * s) D with h | h
  · have : s ≤ μ⁻¹ * D := by rw [inv_mul_eq_div, le_div_iff₀ hμ]; linarith
    calc s * D ^ n ≤ μ⁻¹ * D * D ^ n := by gcongr
      _ = μ⁻¹ * D ^ (n + 1) := by ring
      _ ≤ _ := by linarith
  · calc s * D ^ n ≤ s * (μ * s) ^ n := by gcongr
      _ = μ ^ n * s ^ (n + 1) := by ring
      _ ≤ _ := by linarith

lemma add_pow_le_two_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    (u + v) ^ n ≤ 2 ^ n * (u ^ n + v ^ n) := by
  rcases le_total u v with h | h
  · calc (u + v) ^ n ≤ (2 * v) ^ n := by gcongr; linarith
      _ = 2 ^ n * v ^ n := by rw [mul_pow]
      _ ≤ _ := by gcongr; linarith [pow_nonneg hu n]
  · calc (u + v) ^ n ≤ (2 * u) ^ n := by gcongr; linarith
      _ = 2 ^ n * u ^ n := by rw [mul_pow]
      _ ≤ _ := by gcongr; linarith [pow_nonneg hv n]

lemma abs_sub_le_of_between {L u A : ℝ} (h1 : min u A ≤ L) (h2 : L ≤ max u A) :
    |L - A| ≤ |u - A| := by
  rcases le_total u A with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

lemma pair_centre_bound (m : ℕ) {rx ry D dx dy Lx Ly μ : ℝ} (hrx : 0 ≤ rx) (hry : 0 ≤ ry)
    (hD : 0 ≤ D) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (hμ : 0 < μ)
    (hx : |dx - D| ≤ rx) (hy : |dy - D| ≤ ry)
    (hLx1 : min (dx ^ (m + 2)) (D ^ (m + 2)) ≤ Lx) (hLx2 : Lx ≤ max (dx ^ (m + 2)) (D ^ (m + 2)))
    (hLy1 : min (dy ^ (m + 2)) (D ^ (m + 2)) ≤ Ly) (hLy2 : Ly ≤ max (dy ^ (m + 2)) (D ^ (m + 2))) :
    |Lx - Ly| ≤ ((m : ℝ) + 2) * 4 ^ (m + 2) *
      ((1 + μ ^ (m + 1)) * (rx + ry) ^ (m + 2) + μ⁻¹ * Ly) := by
  set z : ℝ := (m : ℝ) + 2 with hz
  have hz0 : 0 ≤ z := by positivity

  have side : ∀ {d L r : ℝ}, 0 ≤ d → 0 ≤ r → |d - D| ≤ r →
      min (d ^ (m + 2)) (D ^ (m + 2)) ≤ L → L ≤ max (d ^ (m + 2)) (D ^ (m + 2)) →
      |L - D ^ (m + 2)| ≤ z * r * (D + r) ^ (m + 1) := by
    intro d L r hd hr hdr h1 h2
    refine (abs_sub_le_of_between h1 h2).trans ?_
    have key := abs_pow_sub_pow_le d D (m + 2)
    rw [abs_of_nonneg hd, abs_of_nonneg hD] at key
    have hmax : max d D ≤ D + r := max_le (by linarith [(abs_le.mp hdr).2]) (by linarith)
    calc |d ^ (m + 2) - D ^ (m + 2)| ≤ |d - D| * ((m + 2 : ℕ) : ℝ) * max d D ^ (m + 2 - 1) :=
          key
      _ ≤ r * z * (D + r) ^ (m + 1) := by
          have : ((m + 2 : ℕ) : ℝ) = z := by push_cast; ring
          rw [this, show m + 2 - 1 = m + 1 by omega]
          gcongr
      _ = z * r * (D + r) ^ (m + 1) := by ring
  have ex := side hdx hrx hx hLx1 hLx2
  have ey := side hdy hry hy hLy1 hLy2
  set s := rx + ry with hs
  have hs0 : 0 ≤ s := by positivity
  have hsum : |Lx - Ly| ≤ z * s * (D + s) ^ (m + 1) := by
    have h1 : (D + rx) ^ (m + 1) ≤ (D + s) ^ (m + 1) := by gcongr; linarith
    have h2 : (D + ry) ^ (m + 1) ≤ (D + s) ^ (m + 1) := by gcongr; linarith
    calc |Lx - Ly| ≤ |Lx - D ^ (m + 2)| + |Ly - D ^ (m + 2)| := by
          rw [abs_sub_comm Ly]; exact abs_sub_le _ _ _
      _ ≤ z * rx * (D + rx) ^ (m + 1) + z * ry * (D + ry) ^ (m + 1) := add_le_add ex ey
      _ ≤ z * rx * (D + s) ^ (m + 1) + z * ry * (D + s) ^ (m + 1) := by gcongr
      _ = z * s * (D + s) ^ (m + 1) := by ring
  have hK : z * s * (D + s) ^ (m + 1) ≤
      z * 4 ^ (m + 2) * ((1 + μ ^ (m + 1)) * s ^ (m + 2) + μ⁻¹ * Ly) := by
    have hLy0 : 0 ≤ Ly := le_trans (le_min (by positivity) (by positivity)) hLy1
    have hμn : 0 ≤ μ ^ (m + 1) := by positivity
    rcases le_total D (2 * s) with hDs | hDs
    ·
      calc z * s * (D + s) ^ (m + 1) ≤ z * s * (4 * s) ^ (m + 1) := by gcongr; linarith
        _ = z * 4 ^ (m + 1) * s ^ (m + 2) := by ring
        _ ≤ z * 4 ^ (m + 2) * (1 * s ^ (m + 2)) := by
            rw [one_mul]; gcongr; norm_num; omega
        _ ≤ _ := by
            have h3 : 1 * s ^ (m + 2) ≤ (1 + μ ^ (m + 1)) * s ^ (m + 2) + μ⁻¹ * Ly := by
              have := mul_nonneg hμn (pow_nonneg hs0 (m + 2))
              have : 0 ≤ μ⁻¹ * Ly := by positivity
              nlinarith
            exact mul_le_mul_of_nonneg_left h3 (by positivity)
    ·
      have hry2 : ry ≤ D / 2 := by linarith
      have hDy : D / 2 ≤ dy := by linarith [(abs_le.mp hy).1]
      have hLyD : (D / 2) ^ (m + 2) ≤ Ly := by
        refine le_trans (le_min ?_ ?_) hLy1
        · exact pow_le_pow_left₀ (by positivity) hDy _
        · exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have hDz : D ^ (m + 2) ≤ 2 ^ (m + 2) * Ly := by
        have : D ^ (m + 2) = 2 ^ (m + 2) * (D / 2) ^ (m + 2) := by
          rw [← mul_pow]; ring
        rw [this]; gcongr
      have hY := young_nat hs0 hD hμ (m + 1)
      calc z * s * (D + s) ^ (m + 1) ≤ z * s * (2 * D) ^ (m + 1) := by gcongr; linarith
        _ = z * 2 ^ (m + 1) * (s * D ^ (m + 1)) := by ring
        _ ≤ z * 2 ^ (m + 1) * (μ ^ (m + 1) * s ^ (m + 2) + μ⁻¹ * (2 ^ (m + 2) * Ly)) := by
            gcongr
            refine hY.trans ?_
            gcongr
        _ = z * (2 ^ (m + 1) * μ ^ (m + 1) * s ^ (m + 2) + 2 ^ (2 * m + 3) * (μ⁻¹ * Ly)) := by
            ring
        _ ≤ z * (4 ^ (m + 2) * μ ^ (m + 1) * s ^ (m + 2) + 4 ^ (m + 2) * (μ⁻¹ * Ly)) := by
            have e1 : (2 : ℝ) ^ (m + 1) ≤ 4 ^ (m + 2) := by
              calc (2 : ℝ) ^ (m + 1) ≤ 4 ^ (m + 1) := by gcongr; norm_num
                _ ≤ 4 ^ (m + 2) := by gcongr <;> norm_num
            have e2 : (2 : ℝ) ^ (2 * m + 3) ≤ 4 ^ (m + 2) := by
              calc (2 : ℝ) ^ (2 * m + 3) ≤ 2 ^ (2 * m + 4) := by gcongr <;> norm_num
                _ = 4 ^ (m + 2) := by rw [show 2 * m + 4 = 2 * (m + 2) by ring, pow_mul]; norm_num
            gcongr
        _ ≤ _ := by
            have : 0 ≤ s ^ (m + 2) := by positivity
            have : 0 ≤ (4 : ℝ) ^ (m + 2) := by positivity
            nlinarith [mul_nonneg hz0 (mul_nonneg this (pow_nonneg hs0 (m + 2)))]
  exact hsum.trans hK

lemma combine_96 (m : ℕ) {E c S lam K : ℝ} (hE : 0 ≤ E) (hc : 0 < c) (hS : 0 ≤ S)
    (hlam : 1 ≤ lam) (hK : 0 ≤ K) (h1 : E ≤ 2 * lam * c)
    (h2 : ∀ μ : ℝ, 0 < μ → E ≤ K * ((1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c + μ⁻¹ * S)) :
    E ^ 2 ≤ ((K * (2 ^ (m + 3) + 1)) ^ 2 + 4) * lam ^ ((m : ℝ) / ((m : ℝ) + 1)) * c *
      (c + S) := by
  set t := (c + S) / c with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hc]; linarith
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set u := t ^ (1 / ((m : ℝ) + 2)) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow ht1 (by positivity)
  have hut : u ^ (m + 2) = t := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have : 1 / ((m : ℝ) + 2) * ((m + 2 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
  set w := lam ^ (1 / ((m : ℝ) + 1)) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hlam (by positivity)
  have hwl : w ^ (m + 1) = lam := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have : 1 / ((m : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
  have hwp : w ^ m = lam ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; field_simp
  rw [← hwp]
  have hcS : c * (c + S) = c ^ 2 * u ^ (m + 2) := by
    rw [hut, ht]; field_simp
  rw [mul_assoc _ c, hcS]
  have hu0 : 0 < u := by linarith

  have hE2 : E ≤ K * (2 ^ (m + 3) + 1) * c * u ^ (m + 1) := by
    refine (h2 u hu0).trans ?_
    have hSu : u⁻¹ * S ≤ c * u ^ (m + 1) := by
      have : S ≤ c * u ^ (m + 2) := by
        rw [hut, ht, mul_div_cancel₀ _ hc.ne']; linarith
      rw [inv_mul_le_iff₀ hu0]
      calc S ≤ c * u ^ (m + 2) := this
        _ = u * (c * u ^ (m + 1)) := by ring
    have hpu : 1 ≤ u ^ (m + 1) := one_le_pow₀ hu1
    have : (1 + u ^ (m + 1)) * 2 ^ (m + 2) * c + u⁻¹ * S ≤
        (2 ^ (m + 3) + 1) * c * u ^ (m + 1) := by
      have e : (2 : ℝ) ^ (m + 3) = 2 * 2 ^ (m + 2) := by ring
      have h22 : (0 : ℝ) ≤ 2 ^ (m + 2) := by positivity
      rw [e]
      have := mul_nonneg (mul_nonneg h22 hc.le) (sub_nonneg.2 hpu)
      have : (1 + u ^ (m + 1)) * 2 ^ (m + 2) * c + u⁻¹ * S ≤
          (1 + u ^ (m + 1)) * 2 ^ (m + 2) * c + c * u ^ (m + 1) := by linarith
      nlinarith
    calc K * ((1 + u ^ (m + 1)) * 2 ^ (m + 2) * c + u⁻¹ * S)
        ≤ K * ((2 ^ (m + 3) + 1) * c * u ^ (m + 1)) := mul_le_mul_of_nonneg_left this hK
      _ = _ := by ring
  have hC0 : 0 ≤ (K * (2 ^ (m + 3) + 1)) ^ 2 := sq_nonneg _
  have hX : 0 ≤ c ^ 2 * u ^ (m + 2) * w ^ m := by positivity
  rcases le_total u w with huw | huw
  · have hum : u ^ m ≤ w ^ m := pow_le_pow_left₀ hu0.le huw m
    have : E ^ 2 ≤ (K * (2 ^ (m + 3) + 1)) ^ 2 * (c ^ 2 * u ^ (m + 2) * w ^ m) := by
      calc E ^ 2 ≤ (K * (2 ^ (m + 3) + 1) * c * u ^ (m + 1)) ^ 2 := by gcongr
        _ = (K * (2 ^ (m + 3) + 1)) ^ 2 * (c ^ 2 * u ^ (m + 2) * u ^ m) := by ring
        _ ≤ _ := by gcongr
    nlinarith
  · have hum : w ^ (m + 2) ≤ u ^ (m + 2) := pow_le_pow_left₀ (by linarith) huw _
    have : E ^ 2 ≤ 4 * (c ^ 2 * u ^ (m + 2) * w ^ m) := by
      calc E ^ 2 ≤ (2 * lam * c) ^ 2 := by gcongr
        _ = 4 * (c ^ 2 * w ^ (m + 2) * w ^ m) := by rw [← hwl]; ring
        _ ≤ _ := by gcongr
    nlinarith

section pairs

variable {X : Type*}

lemma double_sum_add (R R' : WSet X) (g h : X → ℝ) :
    ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (g x + h y) =
      wsum R g * mass R' + mass R * wsum R' h := by
  simp only [wsum, mass, mul_one, Finset.sum_mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma double_sum_sub (R R' : WSet X) (g h : X → ℝ) :
    ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (g x - h y) =
      wsum R g * mass R' - mass R * wsum R' h := by
  simp only [wsum, mass, mul_one, Finset.sum_mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma wsum_lin (W : WSet X) (p q : ℝ) (u v : X → ℝ) :
    wsum W (fun x => p * u x + q * v x) = p * wsum W u + q * wsum W v := by
  rw [wsum_fadd, wsum_fsmul, wsum_fsmul]

lemma mass_pos_of_wsum_pos {W : WSet X} (hW : IsNonneg W) {f : X → ℝ} (hf : 0 < wsum W f) :
    0 < mass W := by
  rcases (mass_nonneg hW).lt_or_eq with h | h
  · exact h
  · exfalso
    rw [mass_eq_sum, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun x _ => hW x] at h
    have : wsum W f = 0 := Finset.sum_eq_zero fun x hx => by rw [h x hx, zero_mul]
    linarith

variable [PseudoMetricSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]

def Between96 (m : ℕ) (a : X) (C : ι → X) (L : X → ι → ℝ) (x : X) : Prop :=
  ∀ i, min (dist x (C i) ^ (m + 2)) (dist a (C i) ^ (m + 2)) ≤ L x i ∧
    L x i ≤ max (dist x (C i) ^ (m + 2)) (dist a (C i) ^ (m + 2))

lemma assignL_nonneg_of_between {m : ℕ} {a : X} {C : ι → X} {L : X → ι → ℝ} {x : X}
    (hx : Between96 m a C L x) (β : ι → ℝ) : 0 ≤ assignL L β x := by
  obtain ⟨i, -, h⟩ := exists_assignL L β x
  rw [h]; exact le_trans (le_min (by positivity) (by positivity)) (hx i).1

lemma dualF_pair_bound (m : ℕ) (a : X) (C : ι → X) (L : X → ι → ℝ) (β : ι → ℝ) {x y : X}
    (hx : Between96 m a C L x) (hy : Between96 m a C L y) {μ : ℝ} (hμ : 0 < μ) :
    |dualF L β x - dualF L β y| ≤ ((m : ℝ) + 2) * 4 ^ (m + 2) *
      ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) +
        μ⁻¹ * (assignL L β x + assignL L β y)) := by
  set K : ℝ := ((m : ℝ) + 2) * 4 ^ (m + 2)
  have hK : 0 ≤ K := by positivity
  have key : ∀ {x y : X}, Between96 m a C L x → Between96 m a C L y →
      dualF L β y - dualF L β x ≤
        K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + μ⁻¹ * assignL L β x) := by
    intro x y hx hy
    obtain ⟨i, hi, hℓ⟩ := exists_assignL L β x
    have e1 := (mem_tight.mp hi)
    have e2 := dualF_le L β y i
    have pc := pair_centre_bound m (dist_nonneg (x := y) (y := a)) (dist_nonneg (x := x) (y := a))
      (dist_nonneg (x := a) (y := C i)) dist_nonneg dist_nonneg hμ
      (abs_dist_sub_le y a (C i)) (abs_dist_sub_le x a (C i)) (hy i).1 (hy i).2 (hx i).1 (hx i).2
    rw [← hℓ, add_comm (dist y a)] at pc
    have := (abs_le.mp pc).2
    linarith
  have ℓx := assignL_nonneg_of_between hx β
  have ℓy := assignL_nonneg_of_between hy β
  have hμi : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
  have k1 := key hx hy
  have k2 := key hy hx
  rw [add_comm (dist y a)] at k2
  rw [abs_le]; constructor
  · have : K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + μ⁻¹ * assignL L β x) ≤
        K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) +
          μ⁻¹ * (assignL L β x + assignL L β y)) := by
      gcongr; linarith
    linarith
  · have : K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + μ⁻¹ * assignL L β y) ≤
        K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) +
          μ⁻¹ * (assignL L β x + assignL L β y)) := by
      gcongr; linarith
    linarith

end pairs

theorem lemma_9_6 (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (a : X)
      (C : Fin k → X) (L : X → Fin k → ℝ) (lam : ℝ) (β : Fin k → ℝ) (R R' : WSet X)
      (c : ℝ), 1 ≤ lam → IsNonneg R → IsNonneg R' → mass R = mass R' →
      wsum R (fun x => dist x a ^ z) = c → wsum R' (fun x => dist x a ^ z) = c → 0 < c →
      (∀ x, (x ∈ R.support ∨ x ∈ R'.support) → ∀ i,
        min (dist x (C i) ^ z) (dist a (C i) ^ z) ≤ L x i ∧
        L x i ≤ max (dist x (C i) ^ z) (dist a (C i) ^ z) ∧
        |L x i - dist a (C i) ^ z| ≤ lam * dist x a ^ z) →
      (wsum R (dualF L β) - wsum R' (dualF L β)) ^ 2 ≤
        Cz * lam ^ (((z : ℝ) - 2) / ((z : ℝ) - 1)) * c *
          (c + wsum R (assignL L β) + wsum R' (assignL L β)) := by
  obtain ⟨m, rfl⟩ : ∃ m, z = m + 2 := ⟨z - 2, by omega⟩
  set K : ℝ := ((m : ℝ) + 2) * 4 ^ (m + 2) with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨(2 * K * (2 ^ (m + 3) + 1)) ^ 2 + 4, by positivity, ?_⟩
  intro X _ k _ a C L lam β R R' c hlam hR hR' hmass hcR hcR' hc hL
  have hexp : (((m + 2 : ℕ) : ℝ) - 2) / (((m + 2 : ℕ) : ℝ) - 1) = (m : ℝ) / ((m : ℝ) + 1) := by
    push_cast; ring_nf
  rw [hexp, add_assoc]
  set F := dualF L β
  set ℓ := assignL L β
  set S := wsum R ℓ + wsum R' ℓ with hSdef
  have hbet : ∀ x, (x ∈ R.support ∨ x ∈ R'.support) → Between96 m a C L x :=
    fun x hx i => ⟨(hL x hx i).1, (hL x hx i).2.1⟩
  have hS : 0 ≤ S := add_nonneg
    (wsum_nonneg hR fun x hx => assignL_nonneg_of_between (hbet x (Or.inl hx)) β)
    (wsum_nonneg hR' fun x hx => assignL_nonneg_of_between (hbet x (Or.inr hx)) β)
  have ha : 0 < mass R := mass_pos_of_wsum_pos hR (hcR ▸ hc)
  set E := wsum R F - wsum R' F with hEdef
  rw [← sq_abs E]
  refine combine_96 m (abs_nonneg E) hc hS hlam (by positivity : 0 ≤ 2 * K) ?_ ?_
  ·
    set g : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i => dist a (C i) ^ (m + 2) + β i
    have hfg : ∀ x, (x ∈ R.support ∨ x ∈ R'.support) →
        |F x - g| ≤ lam * dist x a ^ (m + 2) := by
      intro x hx
      rw [abs_le]; constructor
      · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k))
          fun i => L x i + β i
        have h1 : g ≤ dist a (C j) ^ (m + 2) + β j := Finset.inf'_le _ (Finset.mem_univ j)
        have h2 := (abs_le.mp (hL x hx j).2.2).1
        have h3 : F x = L x j + β j := hj
        linarith
      · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k))
          fun i => dist a (C i) ^ (m + 2) + β i
        have h1 : F x ≤ L x j + β j := dualF_le L β x j
        have h2 := (abs_le.mp (hL x hx j).2.2).2
        have h3 : g = dist a (C j) ^ (m + 2) + β j := hj
        linarith
    have hsplit : E = wsum R (fun x => F x - g) - wsum R' (fun x => F x - g) := by
      rw [wsum_fsub, wsum_fsub, wsum_const, wsum_const, hmass]; ring
    have b1 : |wsum R (fun x => F x - g)| ≤ lam * c := by
      have u := wsum_mono hR (f := fun x => F x - g)
        (g := fun x => lam * dist x a ^ (m + 2)) fun x hx => (abs_le.mp (hfg x (Or.inl hx))).2
      have l := wsum_mono hR (f := fun x => (-lam) * dist x a ^ (m + 2))
        (g := fun x => F x - g) fun x hx => by
          have := (abs_le.mp (hfg x (Or.inl hx))).1; simp only [neg_mul]; linarith
      rw [wsum_fsmul, hcR] at u l
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have b2 : |wsum R' (fun x => F x - g)| ≤ lam * c := by
      have u := wsum_mono hR' (f := fun x => F x - g)
        (g := fun x => lam * dist x a ^ (m + 2)) fun x hx => (abs_le.mp (hfg x (Or.inr hx))).2
      have l := wsum_mono hR' (f := fun x => (-lam) * dist x a ^ (m + 2))
        (g := fun x => F x - g) fun x hx => by
          have := (abs_le.mp (hfg x (Or.inr hx))).1; simp only [neg_mul]; linarith
      rw [wsum_fsmul, hcR'] at u l
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [hsplit]
    calc _ ≤ |wsum R (fun x => F x - g)| + |wsum R' (fun x => F x - g)| := abs_sub _ _
      _ ≤ lam * c + lam * c := add_le_add b1 b2
      _ = 2 * lam * c := by ring
  ·
    intro μ hμ
    set A : ℝ := mass R
    have hμi : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
    set G : X → ℝ := fun x => (K * (1 + μ ^ (m + 1)) * 2 ^ (m + 2)) * dist x a ^ (m + 2) +
      (K * μ⁻¹) * ℓ x
    have hident : A * E = ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (F x - F y) := by
      rw [double_sum_sub, hEdef, ← hmass]; ring
    have hpt : ∀ x ∈ R.support, ∀ y ∈ R'.support, R x * R' y * |F x - F y| ≤
        R x * R' y * (G x + G y) := by
      intro x hx y hy
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hR x) (hR' y))
      refine (dualF_pair_bound m a C L β (hbet x (Or.inl hx)) (hbet y (Or.inr hy)) hμ).trans ?_
      have hp := add_pow_le_two_pow (dist_nonneg (x := x) (y := a)) (dist_nonneg (x := y) (y := a))
        (m + 2)
      have h0 : 0 ≤ K * (1 + μ ^ (m + 1)) := by positivity
      simp only [G]
      calc K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + μ⁻¹ * (ℓ x + ℓ y))
          = K * (1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + K * μ⁻¹ * (ℓ x + ℓ y) := by
            ring
        _ ≤ K * (1 + μ ^ (m + 1)) * (2 ^ (m + 2) * (dist x a ^ (m + 2) + dist y a ^ (m + 2))) +
              K * μ⁻¹ * (ℓ x + ℓ y) := by gcongr
        _ = _ := by ring
    have hAE : A * |E| ≤ A * (wsum R G + wsum R' G) := by
      rw [← abs_of_pos ha, ← abs_mul, hident, abs_of_pos ha]
      calc |∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (F x - F y)|
          ≤ ∑ x ∈ R.support, ∑ y ∈ R'.support, |R x * R' y * (F x - F y)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * |F x - F y| := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hR x) (hR' y))]
        _ ≤ ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (G x + G y) :=
            Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpt x hx y hy
        _ = wsum R G * mass R' + mass R * wsum R' G := double_sum_add _ _ _ _
        _ = A * (wsum R G + wsum R' G) := by rw [← hmass]; ring
    have hE' : |E| ≤ wsum R G + wsum R' G := le_of_mul_le_mul_left hAE ha
    have hGR : wsum R G = K * (1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c + K * μ⁻¹ * wsum R ℓ := by
      simp only [G]; rw [wsum_lin, hcR]
    have hGR' : wsum R' G = K * (1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c + K * μ⁻¹ * wsum R' ℓ := by
      simp only [G]; rw [wsum_lin, hcR']
    rw [hGR, hGR'] at hE'
    have : K * μ⁻¹ * S ≤ 2 * K * (μ⁻¹ * S) := by nlinarith [mul_nonneg hK (mul_nonneg hμi hS)]
    calc |E| ≤ _ := hE'
      _ = 2 * K * ((1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c) + K * μ⁻¹ * S := by rw [hSdef]; ring
      _ ≤ 2 * K * ((1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c) + 2 * K * (μ⁻¹ * S) := by linarith
      _ = _ := by ring

end CapCoreset
end

section
namespace CapCoreset

open Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable abbrev genSub (V₀ : Submodule ℝ E) (T : Finset E) : Submodule ℝ E :=
  V₀ ⊔ Submodule.span ℝ (T : Set E)

instance genSub_fd (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    FiniteDimensional ℝ (genSub V₀ T) := by
  unfold genSub; infer_instance

instance genSub_hop (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    (genSub V₀ T).HasOrthogonalProjection := inferInstance

end CapCoreset
end

section
namespace CapCoreset

open Finset

section packing

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end packing

namespace PD83

variable {X : Type*} [PseudoMetricSpace X] (S : Finset X) (γ : ℝ) (H : ℕ)

end PD83

section proj
variable {d : ℕ}

end proj

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma Φ_pos (j : Fin A.κ) : 0 < A.Φ j := A.cost_pos j

lemma Φtot_pos_of (j : Fin A.κ) : 0 < A.Φtot :=
  lt_of_lt_of_le (A.Φ_pos j)
    (Finset.single_le_sum (fun i _ => (A.Φ_pos i).le) (Finset.mem_univ j))

lemma sum_pair_wsum (T : ℝ) (ω : A.Ω T) (f : X → ℝ) :
    ∑ s, wsum (A.pair T ω s) f = wsum (A.sample T ω) f - wsum A.retained f := by
  rw [sample, wsum_add, wsum_finset_sum, Fintype.sum_sigma]
  simp only [pair, clusterSample, wsum_smul, wsum_finset_sum, Finset.mul_sum]
  ring

lemma pair_balanced (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    IsBalancedPair (A.part s.1) (A.rz s.1) (A.Φ s.1 / mass (A.part s.1))
      (A.B s.1 (ω s.1 s.2)) :=
  (A.selected_spec s.1).2.1 _

lemma pair_nonneg (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) : IsNonneg (A.pair T ω s) := fun x => by
  simp only [pair, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (div_nonneg (mass_nonneg (A.nonneg _)) (Nat.cast_nonneg _))
    ((A.pair_balanced T ω s).nonneg x)

lemma pair_mass (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    mass (A.pair T ω s) = mass (A.part s.1) / A.m T s.1 := by
  rw [pair, mass_smul, (A.pair_balanced T ω s).mass_eq, mul_one]

lemma pair_cost (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    wsum (A.pair T ω s) (fun x => dist x (A.center s.1) ^ z) = A.Φ s.1 / A.m T s.1 := by
  rw [pair, wsum_smul]
  change mass (A.part s.1) / A.m T s.1 * wsum _ (A.rz s.1) = _
  rw [(A.pair_balanced T ω s).cost_eq]
  have := A.mass_pos s.1
  field_simp

lemma pair_support (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    (A.pair T ω s).support ⊆ (A.part s.1).support :=
  (Finsupp.support_smul).trans (A.pair_balanced T ω s).supp_sub

lemma m_pos (T : ℝ) (s : A.Pairs T) : 0 < (A.m T s.1 : ℝ) := by
  have := s.2.pos; exact_mod_cast this

lemma cost_div_m_le (T : ℝ) (hT : 0 < T) (j : Fin A.κ) (hm : 0 < (A.m T j : ℝ)) :
    A.Φ j / A.m T j ≤ A.Φtot / T := by
  have hΦ := A.Φ_pos j
  have hΦt := A.Φtot_pos_of j
  have hle : T * A.Φ j / A.Φtot ≤ A.m T j := Nat.le_ceil _
  rw [div_le_div_iff₀ hm hT]
  rw [div_le_iff₀ hΦt] at hle
  nlinarith

lemma sum_cost_div_m_le (T : ℝ) : ∑ s : A.Pairs T, A.Φ s.1 / A.m T s.1 ≤ A.Φtot := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (A.m T j) with h | h
  · rw [h]; simp; exact (A.Φ_pos j).le
  · have : (0 : ℝ) < A.m T j := by exact_mod_cast h
    rw [mul_div_cancel₀ _ this.ne']

end RefClustering

theorem lemma_9_3 (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (P : WSet X)
      (αref : ℝ) (A : RefClustering k z P αref) (T η : ℝ) (ω ω' : A.Ω T), 1 ≤ T → 0 < η →
      η < 1 / 2 → ∀ v ∈ A.modErrVecs T η ω ω', ∑ s, v s ^ 2 ≤ Cz := by
  obtain ⟨C6, hC6, h96⟩ := lemma_9_6 z hz
  have hz1 : 1 ≤ z := by omega
  set K : ℝ := z * 2 ^ z with hK
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    have : (1 : ℝ) ≤ 2 ^ z := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨C6 * K, by positivity, ?_⟩
  intro X _ k _ P αref A T η ω ω' hT hη0 hη v hv
  obtain ⟨C, β, rfl⟩ := hv
  rcases isEmpty_or_nonempty (A.Pairs T) with hE | hne
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  obtain ⟨s0⟩ := hne
  have hΦt := A.Φtot_pos_of s0.1
  have hT0 : 0 < T := by linarith
  set L := A.modMat η C
  set lam : ℝ := K / η ^ (z - 1) with hlam
  have hηp : 0 < η ^ (z - 1) := by positivity
  have hηp1 : η ^ (z - 1) ≤ 1 := pow_le_one₀ hη0.le (by linarith)
  have hlam1 : 1 ≤ lam := by rw [hlam, le_div_iff₀ hηp]; nlinarith
  set p : ℝ := ((z : ℝ) - 2) / ((z : ℝ) - 1)

  have hlamp : lam ^ p ≤ K / η ^ (z - 2) := by
    have hz' : (1 : ℝ) < z := by exact_mod_cast (by omega : 1 < z)
    have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
    have hp0 : 0 ≤ p := div_nonneg (by linarith) (by linarith)
    have hp1 : p ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [hlam, Real.div_rpow (by positivity) hηp.le]
    have e : (η ^ (z - 1)) ^ p = η ^ (z - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη0.le, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub hz1, Nat.cast_sub hz]
      simp only [p, Nat.cast_one, Nat.cast_ofNat]
      have : (z : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [e]
    gcongr
    calc K ^ p ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 hp1
      _ = K := Real.rpow_one K
  set ℓ := assignL L β
  have hLnn : ∀ x i, 0 ≤ L x i := fun x i => by
    simp only [L, RefClustering.modMat, modCost]; split_ifs <;> positivity
  have hℓ : ∀ x, 0 ≤ ℓ x := assignL_nonneg hLnn β
  set S : WSet X := A.sample T ω
  set S' : WSet X := A.sample T ω'
  set Den : ℝ := A.Φtot * (A.Φtot + wsum S ℓ + wsum S' ℓ) / (T * η ^ (z - 2))
  have hret : 0 ≤ wsum A.retained ℓ := wsum_nonneg A.retained_nonneg fun x _ => hℓ x
  have hP1 : 0 ≤ ∑ s, wsum (A.pair T ω s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x
  have hP2 : 0 ≤ ∑ s, wsum (A.pair T ω' s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x
  have e1 := A.sum_pair_wsum T ω ℓ
  have e2 := A.sum_pair_wsum T ω' ℓ
  have hSℓ : 0 ≤ wsum S ℓ := by linarith
  have hSℓ' : 0 ≤ wsum S' ℓ := by linarith
  have hDen : 0 < Den := by positivity

  set diff : A.Pairs T → ℝ := fun s =>
    wsum (A.pair T ω s) (dualF L β) - wsum (A.pair T ω' s) (dualF L β)
  set cs : A.Pairs T → ℝ := fun s => A.Φ s.1 / A.m T s.1
  have hpair : ∀ s, diff s ^ 2 ≤ C6 * (K / η ^ (z - 2)) * cs s *
      (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) := by
    intro s
    have hcs : 0 < cs s := div_pos (A.Φ_pos s.1) (A.m_pos T s)
    have hsupp : ∀ x, (x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) →
        A.refc x = A.center s.1 := by
      intro x hx
      refine A.refc_spec s.1 x ?_
      rcases hx with hx | hx
      · exact A.pair_support T ω s hx
      · exact A.pair_support T ω' s hx
    have key := h96 X k (A.center s.1) C L lam β (A.pair T ω s) (A.pair T ω' s) (cs s) hlam1
      (A.pair_nonneg T ω s) (A.pair_nonneg T ω' s)
      (by rw [A.pair_mass, A.pair_mass]) (A.pair_cost T ω s) (A.pair_cost T ω' s) hcs
      (by
        intro x hx i
        have hr := hsupp x hx
        have e : L x i = modCost η z x (A.center s.1) (C i) := by
          simp only [L, RefClustering.modMat, hr]
        rw [e]
        refine ⟨?_, ?_, ?_⟩
        · unfold modCost; split_ifs
          · exact min_le_left _ _
          · exact min_le_right _ _
        · unfold modCost; split_ifs
          · exact le_max_left _ _
          · exact le_max_right _ _
        · have h2 := (lemma_9_2 z hz1 hη0 hη x (A.center s.1) (C i)).2
          rw [hlam, div_mul_eq_mul_div, le_div_iff₀ hηp]
          linarith)
    refine key.trans ?_
    have h0 : 0 ≤ cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) := by
      have := wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x
      have := wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x
      positivity
    calc C6 * lam ^ p * cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)
        = C6 * lam ^ p * (cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)) := by
          ring
      _ ≤ C6 * (K / η ^ (z - 2)) *
            (cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)) := by gcongr
      _ = _ := by ring

  have hcsT : ∀ s, cs s ≤ A.Φtot / T := fun s => A.cost_div_m_le T hT0 s.1 (A.m_pos T s)
  have hsum : ∑ s, cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) ≤
      A.Φtot / T * (A.Φtot + wsum S ℓ + wsum S' ℓ) := by
    have hl : ∀ s, 0 ≤ wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ := fun s =>
      add_nonneg (wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x)
        (wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x)
    have hc0 : ∀ s, 0 ≤ cs s := fun s => (div_pos (A.Φ_pos s.1) (A.m_pos T s)).le
    calc ∑ s, cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)
        ≤ ∑ s, (A.Φtot / T * cs s + A.Φtot / T *
            (wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have := mul_le_mul_of_nonneg_right (hcsT s) (hc0 s)
          have := mul_le_mul_of_nonneg_right (hcsT s) (hl s)
          nlinarith
      _ = A.Φtot / T * (∑ s, cs s + (∑ s, wsum (A.pair T ω s) ℓ + ∑ s, wsum (A.pair T ω' s) ℓ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
          ring
      _ ≤ A.Φtot / T * (A.Φtot + (wsum S ℓ + wsum S' ℓ)) := by
          have hsc := A.sum_cost_div_m_le T
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

  have hv : ∀ s, A.errVec T η ω ω' L β s ^ 2 = diff s ^ 2 / Den := by
    intro s
    have : A.errVec T η ω ω' L β s = diff s / Real.sqrt Den := rfl
    rw [this, div_pow, Real.sq_sqrt hDen.le]
  simp only [hv, ← Finset.sum_div]
  rw [div_le_iff₀ hDen]
  calc ∑ s, diff s ^ 2
      ≤ ∑ s, C6 * (K / η ^ (z - 2)) * cs s *
          (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) :=
        Finset.sum_le_sum fun s _ => hpair s
    _ = C6 * (K / η ^ (z - 2)) *
          ∑ s, cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ C6 * (K / η ^ (z - 2)) * (A.Φtot / T * (A.Φtot + wsum S ℓ + wsum S' ℓ)) := by
        gcongr
    _ = C6 * K * Den := by
        simp only [Den]
        have : η ^ (z - 2) ≠ 0 := by positivity
        field_simp

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace RefClustering
variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace L72
variable {k : ℕ} {ιM : Type*}

end L72

namespace L94
variable {k κ z : ℕ} {ιM : Type*}

abbrev Par (k κ z : ℕ) := Fin k ⊕ (Fin k × Fin κ) ⊕ (Fin k × Fin z)

noncomputable def prj (p : Par k κ z) : (Par k κ z → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Par k κ z => ℝ) p).toAffineMap

end L94

namespace A94

end A94

end CapCoreset
end

section
namespace CapCoreset
open Finset

namespace T55

end T55

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k 1 P αref)

end RefClustering

namespace T55

lemma log3_gt : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]

lemma plog_ge_one {T : ℝ} (hT : 1 ≤ T) : 1 ≤ plog T := by
  have : Real.log 3 ≤ plog T := Real.log_le_log (by norm_num) (by linarith)
  linarith [log3_gt]

end T55

namespace T55

end T55

end CapCoreset
end

section
namespace CapCoreset

open Finset

section reduction

variable {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

end reduction

namespace RefC

variable {X : Type*} [MetricSpace X]

end RefC

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace Hd

end Hd

namespace Hd

lemma plog_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ plog u :=
  Real.log_nonneg (by linarith)

end Hd

section Embed

lemma wsum_mapDomain {Y Z : Type*} (W : WSet Y) (ψ : Y → Z) (f : Z → ℝ) :
    wsum (W.mapDomain ψ) f = wsum W (f ∘ ψ) := by
  classical
  have h1 : ∀ V : WSet Z, wsum V f = V.sum (fun x w => w * f x) := fun V => rfl
  have h2 : ∀ V : WSet Y, wsum V (f ∘ ψ) = V.sum (fun x w => w * f (ψ x)) := fun V => rfl
  rw [h1, h2, Finsupp.sum_mapDomain_index]
  · intro b; simp
  · intro b m1 m2; ring

lemma mass_mapDomain {Y Z : Type*} (W : WSet Y) (ψ : Y → Z) :
    mass (W.mapDomain ψ) = mass W := wsum_mapDomain W ψ _

lemma mapDomain_nonneg {Y Z : Type*} {W : WSet Y} (hW : IsNonneg W) (ψ : Y → Z) :
    IsNonneg (W.mapDomain ψ) := by
  classical
  intro y
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  exact sum_nonneg fun x _ => by
    show 0 ≤ (Finsupp.single (ψ x) (W x)) y
    rw [Finsupp.single_apply]; split_ifs
    · exact hW x
    · exact le_rfl

variable {Y : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

lemma capCost_mono {W : WSet Y} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    {D D' : Y → ι → ℝ} (hD : ∀ x ∈ W.support, ∀ i, D x i ≤ D' x i) :
    capCost W D h ≤ capCost W D' h := by
  obtain ⟨a, ha, hac⟩ := capCost_attained hW hh D'
  rw [← hac]
  refine (capCost_le ha D).trans ?_
  unfold assignCost
  exact sum_le_sum fun x hx => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hD x hx i) (ha.nonneg x i)

lemma capCost_smul {W : WSet Y} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : Y → ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    capCost W (fun x i => c * D x i) h = c * capCost W D h := by
  obtain ⟨a, ha, hac⟩ := capCost_attained hW hh D
  obtain ⟨a', ha', hac'⟩ := capCost_attained hW hh (fun x i => c * D x i)
  have e : ∀ b, assignCost W (fun x i => c * D x i) b = c * assignCost W D b := fun b => by
    unfold assignCost; rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  apply le_antisymm
  · rw [← hac, ← e]; exact capCost_le ha _
  · rw [← hac', e]; exact mul_le_mul_of_nonneg_left (capCost_le ha' D) hc

lemma capCost_nonneg' {W : WSet Y} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    {D : Y → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i) : 0 ≤ capCost W D h := by
  refine le_trans ?_ (dualObj_le_capCost hW hh D 0)
  unfold dualObj
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, sub_zero]
  refine wsum_nonneg hW fun x _ => ?_
  unfold dualF
  exact (le_inf'_iff _ _).2 fun i _ => by simpa using hD x i

lemma capCost_mapDomain {Z : Type*} {W : WSet Y} (hW : IsNonneg W) (ψ : Y → Z) {h : ι → ℝ}
    (hh : IsLoad W h) (D : Z → ι → ℝ) :
    capCost (W.mapDomain ψ) D h = capCost W (fun x i => D (ψ x) i) h := by
  have hW' := mapDomain_nonneg hW ψ
  have hh' : IsLoad (W.mapDomain ψ) h := ⟨hh.1, hh.2.trans (mass_mapDomain W ψ).symm⟩
  have e : ∀ β, dualObj (W.mapDomain ψ) D h β = dualObj W (fun x i => D (ψ x) i) h β :=
    fun β => by unfold dualObj; rw [wsum_mapDomain]; rfl
  obtain ⟨β1, hβ1⟩ := exists_dual_optimal hW' hh' D
  obtain ⟨β2, hβ2⟩ := exists_dual_optimal hW hh (fun x i => D (ψ x) i)
  apply le_antisymm
  · rw [← hβ1, e]; exact dualObj_le_capCost hW hh _ β1
  · rw [← hβ2, ← e]; exact dualObj_le_capCost hW' hh' D β2

end Embed

lemma powCost_nonneg' {Y : Type*} [PseudoMetricSpace Y] {k z : ℕ} (C : Fin k → Y) :
    ∀ x i, 0 ≤ powCost z C x i := fun x i => by unfold powCost; positivity

lemma coreset_trans {Y : Type*} [PseudoMetricSpace Y] {k z : ℕ} [NeZero k] {θ1 θ2 : ℝ}
    (h1 : 0 ≤ θ1) (h2 : 0 ≤ θ2) {P S Q : WSet Y} (hP : IsNonneg P)
    (hPS : IsCapCoreset k z θ1 P S) (hSQ : IsCapCoreset k z θ2 S Q) :
    IsCapCoreset k z ((1 + θ1) * (1 + θ2) - 1) P Q := by
  obtain ⟨hS, hSm, hSc⟩ := hPS
  obtain ⟨hQ, hQm, hQc⟩ := hSQ
  refine ⟨hQ, hQm.trans hSm, fun C h hh => ?_⟩
  have hhS : IsLoad S h := ⟨hh.1, hh.2.trans hSm.symm⟩
  have hhQ : IsLoad Q h := ⟨hh.1, hh.2.trans (hQm.trans hSm).symm⟩
  have a := hSc C h hh
  have b := hQc C h hhS
  have p0 := capCost_nonneg' hP hh (powCost_nonneg' (z := z) C)
  have s0 := capCost_nonneg' hS hhS (powCost_nonneg' (z := z) C)
  have q0 := capCost_nonneg' hQ hhQ (powCost_nonneg' (z := z) C)
  set vP := capCost P (powCost z C) h
  set vS := capCost S (powCost z C) h
  set vQ := capCost Q (powCost z C) h
  rw [abs_le] at a b ⊢
  constructor
  · rcases le_or_gt θ2 1 with ht | ht
    · have e1 : (1 - θ2) * ((1 - θ1) * vP) ≤ (1 - θ2) * vS :=
        mul_le_mul_of_nonneg_left (by linarith [a.1]) (by linarith)
      have e2 : 0 ≤ θ1 * θ2 * vP := by positivity
      nlinarith only [e1, e2, b.1]
    · have : 0 ≤ (θ1 + θ2 + θ1 * θ2 - 1) * vP := mul_nonneg (by nlinarith only [h1, h2, ht]) p0
      nlinarith only [this, q0]
  · have e1 : (1 + θ2) * vS ≤ (1 + θ2) * ((1 + θ1) * vP) :=
      mul_le_mul_of_nonneg_left (by linarith [a.2]) (by linarith)
    nlinarith only [e1, b.2]

theorem coreset_of_embed {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z] [Nonempty Y]
    {k z : ℕ} [NeZero k] {lam θ : ℝ} (hlam : 1 ≤ lam) (hθ : 0 ≤ θ)
    (ψ : Y → Z) {S : WSet Y} (hS : IsNonneg S)
    (hψ : ∀ x ∈ S.support, ∀ y, dist x y ^ z ≤ dist (ψ x) (ψ y) ^ z ∧
      dist (ψ x) (ψ y) ^ z ≤ lam * dist x y ^ z)
    {Q' : WSet Z} (hQ' : IsCapCoreset k z θ (S.mapDomain ψ) Q')
    (hsup : Q'.support ⊆ (S.mapDomain ψ).support) :
    ∃ Q : WSet Y, IsCapCoreset k z (lam * (1 + θ) - 1) S Q ∧ Q.support ⊆ S.support ∧
      size Q ≤ size Q' := by
  classical
  obtain ⟨hQ'n, hQ'm, hQ'c⟩ := hQ'
  set g : Z → Y := Function.invFunOn ψ S.support with hgdef
  have hg : ∀ y ∈ Q'.support, g y ∈ S.support ∧ ψ (g y) = y := fun y hy => by
    have : y ∈ S.support.image ψ := Finsupp.mapDomain_support (hsup hy)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 this
    have hex : ∃ a ∈ (S.support : Set Y), ψ a = ψ x := ⟨x, hx, rfl⟩
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  set Q : WSet Y := Q'.mapDomain g with hQdef
  have hQψ : Q.mapDomain ψ = Q' := by
    rw [hQdef, ← Finsupp.mapDomain_comp]
    conv_rhs => rw [← Finsupp.mapDomain_id (v := Q')]
    exact Finsupp.mapDomain_congr fun y hy => (hg y hy).2
  have hQn : IsNonneg Q := mapDomain_nonneg hQ'n g
  have hQsup : Q.support ⊆ S.support := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    exact (hg y hy).1
  have hQm : mass Q = mass S := by
    rw [show mass Q = mass Q' from mass_mapDomain Q' g, hQ'm, mass_mapDomain]
  refine ⟨Q, ⟨hQn, hQm, fun C h hh => ?_⟩, hQsup, ?_⟩
  · set D := powCost z C with hD
    set D' : Z → Fin k → ℝ := powCost z (fun i => ψ (C i)) with hD'
    have hhQ : IsLoad Q h := ⟨hh.1, hh.2.trans hQm.symm⟩
    have hh' : IsLoad (S.mapDomain ψ) h := ⟨hh.1, hh.2.trans (mass_mapDomain S ψ).symm⟩
    have e1 : capCost Q' D' h = capCost Q (fun x i => D' (ψ x) i) h := by
      rw [← hQψ]; exact capCost_mapDomain hQn ψ hhQ D'
    have e2 : capCost (S.mapDomain ψ) D' h = capCost S (fun x i => D' (ψ x) i) h :=
      capCost_mapDomain hS ψ hh D'
    have hc := hQ'c (fun i => ψ (C i)) h hh'
    rw [← hD', e1, e2] at hc
    have lo : ∀ W : WSet Y, IsNonneg W → IsLoad W h → W.support ⊆ S.support →
        capCost W D h ≤ capCost W (fun x i => D' (ψ x) i) h ∧
          capCost W (fun x i => D' (ψ x) i) h ≤ lam * capCost W D h := by
      intro W hW hhW hsub
      constructor
      · exact capCost_mono hW hhW fun x hx i => (hψ x (hsub hx) (C i)).1
      · rw [← capCost_smul hW hhW D (by linarith)]
        exact capCost_mono hW hhW fun x hx i => (hψ x (hsub hx) (C i)).2
    obtain ⟨q1, q2⟩ := lo Q hQn hhQ hQsup
    obtain ⟨s1, s2⟩ := lo S hS hh subset_rfl
    have s0 := capCost_nonneg' hS hh (powCost_nonneg' (z := z) C)
    have q0 := capCost_nonneg' hQn hhQ (powCost_nonneg' (z := z) C)
    set a := capCost Q D h
    set a' := capCost Q (fun x i => D' (ψ x) i) h
    set sv := capCost S D h
    set sv' := capCost S (fun x i => D' (ψ x) i) h
    rw [abs_le] at hc ⊢
    constructor
    · rcases le_or_gt θ 1 with ht | ht
      · have hA : (1 - θ) * sv ≤ lam * a := by
          have : (1 - θ) * sv ≤ (1 - θ) * sv' := mul_le_mul_of_nonneg_left s1 (by linarith)
          linarith [hc.1]
        have key : lam * ((2 - lam * (1 + θ)) * sv) ≤ (1 - θ) * sv := by
          have : 0 ≤ ((lam - 1) ^ 2 + θ * (lam ^ 2 - 1)) * sv := by
            have : 0 ≤ lam ^ 2 - 1 := by nlinarith only [hlam]
            positivity
          nlinarith only [this]
        have : lam * ((2 - lam * (1 + θ)) * sv) ≤ lam * a := key.trans hA
        have := le_of_mul_le_mul_left this (by linarith)
        linarith
      · have : 0 ≤ (lam * (1 + θ) - 2) * sv := mul_nonneg (by nlinarith only [hlam, ht]) s0
        nlinarith only [this, q0]
    · have : (1 + θ) * sv' ≤ (1 + θ) * (lam * sv) := mul_le_mul_of_nonneg_left s2 (by linarith)
      nlinarith only [this, q1, hc.2]
  · unfold size
    exact (card_le_card Finsupp.mapDomain_support).trans card_image_le

namespace Hd

lemma plog_pow_y {c x y : ℝ} {n : ℕ} (hn : 1 ≤ n) (hc : 0 ≤ c) (hx0 : 0 ≤ x)
    (hx : x ≤ y ^ n) (hy : 2 ≤ y) : plog (c * x) ≤ (Real.log (c + 1) + n) * plog y := by
  have hpl := T55.plog_ge_one (by linarith : (1:ℝ) ≤ y)
  have h0 : c * x ≤ c * (2 + y) ^ n :=
    mul_le_mul_of_nonneg_left (hx.trans (pow_le_pow_left₀ (by linarith) (by linarith) n)) hc
  have h2 : (2 + y) ≤ (2 + y) ^ n := by
    calc (2 + y) = (2 + y) ^ 1 := (pow_one _).symm
      _ ≤ (2 + y) ^ n := pow_le_pow_right₀ (by linarith) hn
  have h1 : 2 + c * x ≤ (c + 1) * (2 + y) ^ n := by nlinarith only [h0, h2, hy]
  have hlc : 0 ≤ Real.log (c + 1) := Real.log_nonneg (by linarith)
  calc plog (c * x) = Real.log (2 + c * x) := rfl
    _ ≤ Real.log ((c + 1) * (2 + y) ^ n) := Real.log_le_log (by positivity) h1
    _ = Real.log (c + 1) + n * plog y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; rfl
    _ ≤ _ := by nlinarith only [hpl, hlc]

lemma plog_rpow_le {w a : ℝ} (hw : 0 ≤ w) (ha : 0 < a) : plog w ^ a ≤ a ^ a * (2 + w) := by
  have h1 : plog w ≤ a * (2 + w) ^ a⁻¹ := by
    have := Real.log_le_rpow_div (show (0:ℝ) ≤ 2 + w by linarith) (inv_pos.2 ha)
    calc plog w = Real.log (2 + w) := rfl
      _ ≤ (2 + w) ^ a⁻¹ / a⁻¹ := this
      _ = a * (2 + w) ^ a⁻¹ := by field_simp
  have h0 : 0 ≤ plog w := plog_nonneg hw
  calc plog w ^ a ≤ (a * (2 + w) ^ a⁻¹) ^ a := Real.rpow_le_rpow h0 h1 ha.le
    _ = a ^ a * ((2 + w) ^ a⁻¹) ^ a := Real.mul_rpow ha.le (by positivity)
    _ = a ^ a * (2 + w) := by rw [Real.rpow_inv_rpow (by linarith) ha.ne']

end Hd

lemma coreset_mono {Y : Type*} [PseudoMetricSpace Y] {k z : ℕ} [NeZero k] {ε ε' : ℝ}
    (hεε : ε ≤ ε') {P Q : WSet Y} (hP : IsNonneg P) (h : IsCapCoreset k z ε P Q) :
    IsCapCoreset k z ε' P Q := by
  obtain ⟨hQ, hm, hc⟩ := h
  refine ⟨hQ, hm, fun C h hh => (hc C h hh).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hεε (capCost_nonneg' hP hh (powCost_nonneg' (z := z) C))

lemma plog_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : plog a ≤ plog b :=
  Real.log_le_log (by linarith) (by linarith)

lemma plog_le_self {y : ℝ} (hy : 0 ≤ y) : plog y ≤ 2 + y := by
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 + y by linarith)
  show Real.log (2 + y) ≤ 2 + y; linarith

end CapCoreset
end

section
namespace CapCoreset

open Finset

section clipcost

variable {X : Type*} [PseudoMetricSpace X] {z : ℕ} {η : ℝ}

end clipcost

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace C95

variable {k : ℕ} {ιM : Type*}

abbrev Par (k : ℕ) := Fin k ⊕ Fin k

noncomputable def prj (p : Par k) : (Par k → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Par k => ℝ) p).toAffineMap

end C95

lemma one_add_pow_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : ℕ) :
    (1 + t) ^ z ≤ 1 + z * 2 ^ z * t := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp
  have key := abs_pow_sub_pow_le (1 + t) 1 z
  have hp1 : (1:ℝ) ≤ (1 + t) ^ z := one_le_pow₀ (by linarith)
  have hp0 : (0:ℝ) ≤ (1 + t) ^ z - 1 := by linarith
  have ht1' : (0:ℝ) ≤ 1 + t := by linarith
  rw [one_pow, abs_of_nonneg hp0, show (1 + t) - 1 = t by ring, abs_of_nonneg ht0,
    abs_of_nonneg ht1', abs_one, max_eq_left (by linarith)] at key
  have h1 : (1 + t) ^ (z - 1) ≤ 2 ^ (z - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : (2:ℝ) ^ (z - 1) ≤ 2 ^ z := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : t * z * (1 + t) ^ (z - 1) ≤ t * z * 2 ^ z :=
    mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  nlinarith only [key, h3]

end CapCoreset
end

section
namespace CapCoreset

open Finset

namespace Pw

end Pw

theorem powers91_small (hDudley : DudleyInequality) (z : ℕ) (hz : 2 ≤ z) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ K : ℝ, 0 < K ∧ ∀ (d k : ℕ) [NeZero k] (P : WSet (Euc d)), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ K * ((k:ℝ) ^ 2 * ε⁻¹ ^ z) * plog (k / ε) ^ (c + 2) := by
  obtain ⟨C93, hC93, h93⟩ := lemma_9_3 z hz
  obtain ⟨C94, hC94, h94⟩ := lemma_9_4 z hz
  have hz1 : 1 ≤ z := by omega
  have hzr : (1:ℝ) ≤ z := by exact_mod_cast hz1
  have h2z : (1:ℝ) ≤ 2 ^ z := one_le_pow₀ (by norm_num)
  set Mz : ℝ := 10 * z * 2 ^ z with hMz
  have hMz1 : 1 ≤ Mz := by rw [hMz]; nlinarith only [hzr, h2z]
  set Rz : ℝ := Real.sqrt C93 + 1 with hRz
  have hRz1 : 1 ≤ Rz := by rw [hRz]; linarith [Real.sqrt_nonneg C93]
  have hRz2 : C93 ≤ Rz ^ 2 := by
    rw [hRz, add_sq, Real.sq_sqrt hC93.le]; have := Real.sqrt_nonneg C93; nlinarith only [this]
  obtain ⟨Kf, hKf, hPF⟩ := powers_of_family hDudley z hz C94 Rz Mz hC94.le hRz1 hMz1
  set c3 : ℝ := Real.log (2 * C94 + 1 + 1) + ((2:ℕ):ℝ) with hc3
  have hc31 : 1 ≤ c3 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 * C94 + 1 + 1 by linarith); rw [hc3]; push_cast; linarith
  refine ⟨C94, hC94.le, Kf * (2 * C94 + 1) * c3 ^ (C94 + 2), by positivity, ?_⟩
  intro d k _ P hP ε hε hε2
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  set η : ℝ := ε / Mz with hη
  have hη0 : 0 < η := by positivity
  have hηε : η ≤ ε := div_le_self hε.le hMz1
  have hη2 : η < 1 / 2 := by linarith
  have hδ : (z:ℝ) * 2 ^ z * η = ε / 10 := by rw [hη, hMz]; field_simp
  set B : ℝ := (2 * C94 + 1) * (k:ℝ) ^ 2 with hB
  have hkk : (k:ℝ) ≤ (k:ℝ) ^ 2 := by nlinarith only [hk1]
  have hkB : (k:ℝ) ≤ B := by rw [hB]; nlinarith only [hkk, hC94, hk1]
  have hmn : ∀ (A : RefClustering k z P (2 ^ z)) C x i, 0 ≤ A.modMat η C x i := by
    intro A C x i; simp only [RefClustering.modMat, modCost]; split_ifs <;> positivity
  obtain ⟨Q, hQ, hQs, hQz⟩ := hPF (Euc d) k P hP B ε hkB hε hε2
    (fun A C => A.modMat η C) (fun A C x i => hmn A C x i)
    (by
      intro A C x i
      have h := (lemma_9_2 z hz1 hη0 hη2 x (A.refc x) (C i)).1
      rw [hδ, abs_le] at h
      simp only [RefClustering.modMat, powCost]
      constructor <;> nlinarith only [h])
    (by
      intro A T ω ω' C β hT
      exact (h93 (Euc d) k P (2 ^ z) A T η ω ω' hT hη0 hη2 _ ⟨C, β, rfl⟩).trans hRz2)
    (by
      intro A T ω ω' α hT hα0 hα1
      obtain ⟨N, hN, hNc⟩ := h94 d k P (2 ^ z) A T η ω ω' α hT hα0 hα1 hη0 hη2
      refine ⟨N, hN, hNc.trans ?_⟩
      have hu : 1 ≤ α⁻¹ ^ 2 :=
        one_le_pow₀ (by rw [le_inv_comm₀ (by norm_num) hα0]; simpa using hα1)
      set p := plog ((T + ↑k) * ↑k / (α * η)) ^ C94
      have hp : 0 ≤ p := Real.rpow_nonneg (Hd.plog_nonneg (by positivity)) _
      have h1 : C94 * ((k:ℝ) ^ 2 + k * α⁻¹ ^ 2) ≤ (2 * C94 + 1) * (k:ℝ) ^ 2 * α⁻¹ ^ 2 := by
        have a1 : (k:ℝ) ^ 2 ≤ (k:ℝ) ^ 2 * α⁻¹ ^ 2 := le_mul_of_one_le_right (by positivity) hu
        have a2 : (k:ℝ) * α⁻¹ ^ 2 ≤ (k:ℝ) ^ 2 * α⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hkk (by positivity)
        have a3 : 0 ≤ (k:ℝ) ^ 2 * α⁻¹ ^ 2 := by positivity
        nlinarith only [a1, a2, a3, hC94]
      rw [show B * p / α ^ 2 = (2 * C94 + 1) * (k:ℝ) ^ 2 * α⁻¹ ^ 2 * p by
        rw [hB, inv_pow, div_eq_mul_inv]; ring]
      exact mul_le_mul_of_nonneg_right h1 hp)
  refine ⟨Q, hQ, hQs, hQz.trans ?_⟩

  have hy2 : 2 ≤ (k:ℝ) / ε := by rw [div_eq_mul_inv]; nlinarith only [hk1, hei]
  have hxy : (k:ℝ) ^ 2 / ε ≤ ((k:ℝ) / ε) ^ 2 := by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
    have : ε⁻¹ ≤ (ε ^ 2)⁻¹ := by rw [← inv_pow, sq]; nlinarith only [hei]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hpl := Hd.plog_pow_y (c := 2 * C94 + 1) (n := 2) (by norm_num) (by linarith)
    (by positivity) hxy hy2
  rw [← hc3] at hpl
  have e : B / ε = (2 * C94 + 1) * ((k:ℝ) ^ 2 / ε) := by rw [hB]; ring
  rw [e]
  have h1 : plog ((2 * C94 + 1) * ((k:ℝ) ^ 2 / ε)) ^ (C94 + 2) ≤ (c3 * plog (k / ε)) ^ (C94 + 2) :=
    Real.rpow_le_rpow (Hd.plog_nonneg (by positivity)) hpl (by linarith)
  rw [Real.mul_rpow (by linarith) (Hd.plog_nonneg (by linarith))] at h1
  have h0 : 0 ≤ Kf * (B * ε⁻¹ ^ z) := by positivity
  calc Kf * (B * ε⁻¹ ^ z) * plog ((2 * C94 + 1) * ((k:ℝ) ^ 2 / ε)) ^ (C94 + 2)
      ≤ Kf * (B * ε⁻¹ ^ z) * (c3 ^ (C94 + 2) * plog (k / ε) ^ (C94 + 2)) :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = _ := by rw [hB]; ring

lemma log_card_gen {K a w card : ℝ} (e : ℕ) (hK : 0 < K) (ha : 0 < a) (hw : 2 ≤ w)
    (hcard : 1 ≤ card) (h : card ≤ K * w ^ e * plog w ^ a) :
    Real.log card ≤ (Real.log (2 * K * a ^ a + 1) + (e + 1)) * plog w := by
  have hpw := T55.plog_ge_one (by linarith : (1:ℝ) ≤ w)
  have h1 : plog w ^ a ≤ a ^ a * (2 * w) :=
    (Hd.plog_rpow_le (by linarith) ha).trans (mul_le_mul_of_nonneg_left (by linarith)
      (by positivity))
  set c7 : ℝ := 2 * K * a ^ a + 1 with hc7
  have hc7' : 0 ≤ 2 * K * a ^ a := by positivity
  have hc71 : 1 ≤ c7 := by linarith
  have hcw : card ≤ c7 * w ^ (e + 1) := by
    have hwe : 0 ≤ K * w ^ e := by positivity
    have := mul_le_mul_of_nonneg_left h1 hwe
    have e1 : K * w ^ e * (a ^ a * (2 * w)) = (2 * K * a ^ a) * w ^ (e + 1) := by ring
    have hw1 : 0 ≤ w ^ (e + 1) := by positivity
    nlinarith only [this, e1, h, hw1]
  have hlog : Real.log card ≤ Real.log c7 + (e + 1) * Real.log w := by
    have e2 : Real.log (c7 * w ^ (e + 1)) = Real.log c7 + (e + 1) * Real.log w := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    rw [← e2]
    exact Real.log_le_log (by linarith) hcw
  have hlw : Real.log w ≤ plog w := Real.log_le_log (by linarith) (by linarith)
  have hlc : 0 ≤ Real.log c7 := Real.log_nonneg hc71
  have he0 : (0:ℝ) ≤ (e:ℝ) + 1 := by positivity
  have := mul_le_mul_of_nonneg_left hlw he0
  nlinarith only [hlog, this, hlc, hpw]

open Classical in
set_option maxHeartbeats 4000000 in

theorem powers91_large (hTE : TerminalEmbeddingLemma) (hDudley : DudleyInequality) (z : ℕ)
    (hz : 2 ≤ z) :
    ∃ cb : ℝ, 0 ≤ cb ∧ ∃ Kb : ℝ, 0 < Kb ∧ ∀ (d k : ℕ) [NeZero k] (P : WSet (Euc d)),
      IsNonneg P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ Kb * (k * ε⁻¹ ^ (z + 2)) * plog (k / ε) ^ cb := by
  obtain ⟨cs, hcs, Ks, hKs, hSm⟩ := powers91_small hDudley z hz
  obtain ⟨K95, hK95, h95⟩ := lemma_9_5 hDudley z hz
  obtain ⟨CTE, hCTE, hte⟩ := hTE
  have hzr : (2:ℝ) ≤ z := by exact_mod_cast hz
  have h2z : (1:ℝ) ≤ 2 ^ z := one_le_pow₀ (by norm_num)
  set G : ℝ := (z:ℝ) * 2 ^ z with hG
  have hG1 : 1 ≤ G := by rw [hG]; nlinarith only [hzr, h2z]

  set c8 : ℝ := (Real.log (2 * Ks * (cs + 2) ^ (cs + 2) + 1) + (((z + 2 : ℕ) : ℝ) + 1)) *
    (Real.log (10 + 1) + ((1:ℕ):ℝ)) with hc8
  have hc80 : 0 ≤ c8 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 * Ks * (cs + 2) ^ (cs + 2) + 1 by
      have : 0 ≤ 2 * Ks * (cs + 2) ^ (cs + 2) := by positivity
      linarith)
    have := Real.log_nonneg (show (1:ℝ) ≤ 10 + 1 by norm_num)
    rw [hc8]; positivity
  set c9 : ℝ := (CTE * c8 + 1) * (100 * G ^ 2) + 1 with hc9
  have hc91 : 1 ≤ c9 := by
    have : 0 ≤ (CTE * c8 + 1) * (100 * G ^ 2) := by positivity
    rw [hc9]; linarith
  set c10 : ℝ := Real.log (200 * c9 + 1) + ((4:ℕ):ℝ) with hc10
  have hc101 : 1 ≤ c10 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 200 * c9 + 1 by linarith); rw [hc10]; push_cast; linarith
  set Kb : ℝ := K95 * c9 * 10 ^ z * c10 ^ K95 + 1 with hKb
  have hKb1 : 1 ≤ Kb := by
    have : 0 ≤ K95 * c9 * 10 ^ z * c10 ^ K95 := by positivity
    rw [hKb]; linarith
  refine ⟨K95 + 1, by linarith, Kb, by linarith, ?_⟩
  intro d k _ P hP ε hε hε2
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  set θ : ℝ := ε / 10 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ20 : θ ≤ 1 / 20 := by rw [hθ]; linarith
  have hθ2 : θ < 1 / 2 := by linarith
  have hθi : θ⁻¹ = 10 * ε⁻¹ := by rw [hθ]; field_simp
  set αT : ℝ := θ / G with hαT
  have hαT0 : 0 < αT := by positivity
  have hαTθ : αT ≤ θ := div_le_self hθ0.le hG1
  have hαT2 : αT < 1 / 2 := by linarith
  have hαTi : αT⁻¹ = G * θ⁻¹ := by rw [hαT]; field_simp
  have hlam : (1 + αT) ^ z ≤ 1 + θ := by
    have := one_add_pow_le hαT0.le (by linarith) z
    have e : (z:ℝ) * 2 ^ z * αT = θ := by rw [hαT, hG]; field_simp
    linarith
  have hy2 : 2 ≤ (k:ℝ) / ε := by rw [div_eq_mul_inv]; nlinarith only [hk1, hei]
  set Pk : ℝ := plog (k / ε) with hPk
  have hPk1 : 1 ≤ Pk := T55.plog_ge_one (by linarith)
  have hPkc : 1 ≤ Pk ^ (K95 + 1) := Real.one_le_rpow hPk1 (by linarith)
  have he3 : 1 ≤ ε⁻¹ ^ (z + 2) := one_le_pow₀ (by linarith)
  have htarget : 1 ≤ Kb * (k * ε⁻¹ ^ (z + 2)) * Pk ^ (K95 + 1) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hKb1 (one_le_mul_of_one_le_of_one_le hk1 he3)) hPkc
  obtain ⟨S, hSc, hSs, hSz⟩ := hSm d k P hP θ hθ0 hθ2
  have hSnn : IsNonneg S := hSc.1
  by_cases hS2 : S.support.card < 2
  · refine ⟨S, coreset_mono (by linarith) hP hSc, hSs, ?_⟩
    have : (size S : ℝ) ≤ 1 := by
      unfold size; exact_mod_cast (by omega : S.support.card ≤ 1)
    linarith
  push Not at hS2
  obtain ⟨m, hm, ψ, hψ⟩ := hte d S.support hS2 αT hαT0 hαT2
  set S' := S.mapDomain ψ with hS'
  have hS'nn := mapDomain_nonneg hSnn ψ
  obtain ⟨Q', hQ'c, hQ's, hQ'z⟩ := h95 m k hk S' hS'nn θ hθ0 hθ2
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hψ' : ∀ x ∈ S.support, ∀ y, dist x y ^ z ≤ dist (ψ x) (ψ y) ^ z ∧
      dist (ψ x) (ψ y) ^ z ≤ (1 + αT) ^ z * dist x y ^ z := by
    intro x hx y
    obtain ⟨l1, l2⟩ := hψ x hx y
    rw [dist_eq_norm, dist_eq_norm]
    refine ⟨pow_le_pow_left₀ (norm_nonneg _) l1 z, ?_⟩
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) l2 z
  have hlam1 : 1 ≤ (1 + αT) ^ z := one_le_pow₀ (by linarith)
  obtain ⟨Q, hQc, hQs, hQz⟩ := coreset_of_embed (lam := (1 + αT) ^ z) (θ := θ) hlam1
    hθ0.le ψ hSnn hψ' hQ'c hQ's
  have hθ2' : 0 ≤ (1 + αT) ^ z * (1 + θ) - 1 := by nlinarith only [hlam1, hθ0]
  have hPQ := coreset_trans hθ0.le hθ2' hP hSc hQc
  refine ⟨Q, coreset_mono ?_ hP hPQ, hQs.trans hSs, ?_⟩
  · have hεθ : ε = 10 * θ := by rw [hθ]; ring
    have h1 : (1 + θ) * ((1 + αT) ^ z * (1 + θ)) ≤ (1 + θ) * ((1 + θ) * (1 + θ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam (by linarith)) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hθ20 hθ0.le
    have h3 := mul_le_mul_of_nonneg_left hθ20 (mul_nonneg hθ0.le hθ0.le)
    rw [hεθ]
    nlinarith only [h1, h2, h3, hθ0]

  have hcard1 : (1:ℝ) ≤ S.support.card := by exact_mod_cast (by omega : 1 ≤ S.support.card)
  set w : ℝ := k / θ with hw
  have hwe : w = 10 * (k / ε) := by rw [hw, div_eq_mul_inv, hθi, div_eq_mul_inv]; ring
  have hw2 : 2 ≤ w := by rw [hwe]; linarith
  have hSw : (S.support.card : ℝ) ≤ Ks * w ^ (z + 2) * plog w ^ (cs + 2) := by
    have h1 : (size S : ℝ) = S.support.card := rfl
    rw [← h1]
    refine hSz.trans ?_
    have hθk : (k / θ : ℝ) = w := rfl
    have hkw : (k:ℝ) ^ 2 * θ⁻¹ ^ z ≤ w ^ (z + 2) := by
      rw [hw, div_eq_mul_inv, mul_pow, pow_add, pow_add]
      have hθ1 : 1 ≤ θ⁻¹ := by rw [hθi]; linarith
      have a1 : (k:ℝ) ^ 2 ≤ (k:ℝ) ^ z * k ^ 2 :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk1)
      have a2 : (1:ℝ) ≤ θ⁻¹ ^ 2 := one_le_pow₀ hθ1
      have a3 : 0 ≤ θ⁻¹ ^ z := by positivity
      calc (k:ℝ) ^ 2 * θ⁻¹ ^ z ≤ ((k:ℝ) ^ z * k ^ 2) * (θ⁻¹ ^ z * θ⁻¹ ^ 2) :=
            mul_le_mul a1 (le_mul_of_one_le_right a3 a2) a3 (by positivity)
        _ = _ := by ring
    have hpl : plog ((k:ℝ) / θ) ^ (cs + 2) = plog w ^ (cs + 2) := rfl
    have h0 : 0 ≤ plog w ^ (cs + 2) := Real.rpow_nonneg (Hd.plog_nonneg (by linarith)) _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkw hKs.le) h0
    calc Ks * ((k:ℝ) ^ 2 * θ⁻¹ ^ z) * plog ((k:ℝ) / θ) ^ (cs + 2) ≤
        Ks * w ^ (z + 2) * plog w ^ (cs + 2) := this
      _ = _ := rfl
  have hL0 := log_card_gen (z + 2) hKs (by linarith) hw2 hcard1 hSw
  have hpw : plog w ≤ (Real.log (10 + 1) + ((1:ℕ):ℝ)) * Pk := by
    have := Hd.plog_pow_y (c := 10) (x := k / ε) (y := k / ε) (n := 1) le_rfl (by norm_num)
      (by linarith) (by rw [pow_one]) hy2
    rw [← hwe] at this; exact this
  have hL : Real.log S.support.card ≤ c8 * Pk := by
    refine hL0.trans ?_
    have h0 : 0 ≤ Real.log (2 * Ks * (cs + 2) ^ (cs + 2) + 1) + (((z + 2 : ℕ) : ℝ) + 1) := by
      have := Real.log_nonneg (show (1:ℝ) ≤ 2 * Ks * (cs + 2) ^ (cs + 2) + 1 by
        have : 0 ≤ 2 * Ks * (cs + 2) ^ (cs + 2) := by positivity
        linarith)
      positivity
    have := mul_le_mul_of_nonneg_left hpw h0
    rw [hc8]; linarith
  have hm1 : (m:ℝ) + 1 ≤ c9 * ε⁻¹ ^ 2 * Pk := by
    have h1 : (m:ℝ) ≤ CTE * αT⁻¹ ^ 2 * (c8 * Pk) :=
      hm.trans (mul_le_mul_of_nonneg_left hL (by positivity))
    have e : αT⁻¹ ^ 2 = 100 * G ^ 2 * ε⁻¹ ^ 2 := by rw [hαTi, hθi]; ring
    have h2 : 1 ≤ ε⁻¹ ^ 2 * Pk := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hPk1
    have e2 : c9 * ε⁻¹ ^ 2 * Pk = CTE * (100 * G ^ 2 * ε⁻¹ ^ 2) * (c8 * Pk) +
        100 * G ^ 2 * (ε⁻¹ ^ 2 * Pk) + ε⁻¹ ^ 2 * Pk := by rw [hc9]; ring
    have h3 : 1 ≤ 100 * G ^ 2 * (ε⁻¹ ^ 2 * Pk) := by
      have : 1 ≤ 100 * G ^ 2 := by nlinarith only [hG1]
      exact one_le_mul_of_one_le_of_one_le this h2
    rw [e] at h1
    rw [e2]; linarith
  have hPk2 : Pk ≤ 2 * ((k:ℝ) / ε) := by
    have := plog_le_self (show (0:ℝ) ≤ k / ε by linarith); linarith
  have harg : (k:ℝ) * ((m:ℝ) + 1) / θ ≤ 200 * c9 * ((k:ℝ) / ε) ^ 4 := by
    rw [div_eq_mul_inv, hθi]
    have h1 : (k:ℝ) * ((m:ℝ) + 1) * (10 * ε⁻¹) ≤ k * (c9 * ε⁻¹ ^ 2 * Pk) * (10 * ε⁻¹) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by linarith)) (by positivity)
    have h2 : (k:ℝ) * (c9 * ε⁻¹ ^ 2 * Pk) * (10 * ε⁻¹) ≤
        k * (c9 * ε⁻¹ ^ 2 * (2 * ((k:ℝ) / ε))) * (10 * ε⁻¹) := by
      have : 0 ≤ (k:ℝ) * c9 * ε⁻¹ ^ 2 * (10 * ε⁻¹) := by positivity
      nlinarith only [this, hPk2]
    have h4 : (k:ℝ) * (c9 * ε⁻¹ ^ 2 * (2 * ((k:ℝ) / ε))) * (10 * ε⁻¹) =
        200 * c9 * (k * k * ε⁻¹ ^ 4) / 10 := by rw [div_eq_mul_inv]; ring
    have h5 : (k:ℝ) * k * ε⁻¹ ^ 4 ≤ ((k:ℝ) / ε) ^ 4 := by
      rw [div_pow, div_eq_mul_inv, ← inv_pow]
      have : (k:ℝ) * k ≤ k ^ 4 := by
        have h := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ k * k)
          (one_le_mul_of_one_le_of_one_le hk1 hk1)
        nlinarith only [h]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 200 * c9)
    have h7 : 0 ≤ 200 * c9 * (k * k * ε⁻¹ ^ 4) := by positivity
    linarith
  have hpl : plog ((k:ℝ) * ((m:ℝ) + 1) / θ) ≤ c10 * Pk := by
    refine (plog_mono (by positivity) harg).trans ?_
    have := Hd.plog_pow_y (c := 200 * c9) (x := ((k:ℝ) / ε) ^ 4) (y := (k:ℝ) / ε) (n := 4)
      (by norm_num) (by positivity) (by positivity) le_rfl hy2
    rw [hc10]; exact this
  have hpl2 : plog ((k:ℝ) * ((m:ℝ) + 1) / θ) ^ K95 ≤ c10 ^ K95 * Pk ^ K95 := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (Hd.plog_nonneg (by positivity)) hpl hK95.le
  have hQ'z2 : (size Q' : ℝ) ≤ K95 * (k * (c9 * ε⁻¹ ^ 2 * Pk) * θ⁻¹ ^ z) *
      (c10 ^ K95 * Pk ^ K95) := by
    refine hQ'z.trans (mul_le_mul ?_ hpl2 (Real.rpow_nonneg (Hd.plog_nonneg (by positivity)) _)
      (by positivity))
    refine mul_le_mul_of_nonneg_left ?_ hK95.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by linarith))
      (by positivity)
  have hPe : Pk ^ (K95 + 1) = Pk * Pk ^ K95 := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]; ring
  have e : K95 * (k * (c9 * ε⁻¹ ^ 2 * Pk) * θ⁻¹ ^ z) * (c10 ^ K95 * Pk ^ K95) =
      (K95 * c9 * 10 ^ z * c10 ^ K95) * (k * ε⁻¹ ^ (z + 2)) * Pk ^ (K95 + 1) := by
    rw [hPe, hθi, mul_pow, pow_add]; ring
  have hfin : (K95 * c9 * 10 ^ z * c10 ^ K95) * (k * ε⁻¹ ^ (z + 2)) * Pk ^ (K95 + 1) ≤
      Kb * (k * ε⁻¹ ^ (z + 2)) * Pk ^ (K95 + 1) := by
    have : 0 ≤ (k * ε⁻¹ ^ (z + 2)) * Pk ^ (K95 + 1) := by positivity
    rw [hKb]; nlinarith only [this]
  have hQz' : (size Q : ℝ) ≤ size Q' := by exact_mod_cast hQz
  linarith

theorem theorem_9_1 (hTE : TerminalEmbeddingLemma) (hDudley : DudleyInequality) (z : ℕ)
    (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * ε⁻¹ ^ z * min (k : ℝ) (ε⁻¹ ^ 2)) * plog (k / ε) ^ C := by
  obtain ⟨ca, hca, Ka, hKa, hA⟩ := powers91_small hDudley z hz
  obtain ⟨cb, hcb, Kb, hKb, hB⟩ := powers91_large hTE hDudley z hz
  set C : ℝ := Ka + Kb + ca + cb + 2 with hC
  refine ⟨C, by positivity, ?_⟩
  intro d k hk P hP ε hε hε2
  haveI : NeZero k := ⟨by omega⟩
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  have hy2 : 2 ≤ (k:ℝ) / ε := by rw [div_eq_mul_inv]; nlinarith only [hk1, hei]
  have hPk1 : 1 ≤ plog (k / ε) := T55.plog_ge_one (by linarith)
  rcases le_or_gt (k:ℝ) (ε⁻¹ ^ 2) with hs | hs
  · obtain ⟨Q, hQ, hQs, hQz⟩ := hA d k P hP ε hε hε2
    refine ⟨Q, hQ, hQs, hQz.trans ?_⟩
    rw [min_eq_left hs]
    have h1 : plog (k / ε) ^ (ca + 2) ≤ plog (k / ε) ^ C :=
      Real.rpow_le_rpow_of_exponent_le hPk1 (by rw [hC]; linarith)
    have h0 : 0 ≤ (k:ℝ) ^ 2 * ε⁻¹ ^ z := by positivity
    have h2 : Ka * ((k:ℝ) ^ 2 * ε⁻¹ ^ z) ≤ C * (k * ε⁻¹ ^ z * k) := by
      rw [show (k:ℝ) * ε⁻¹ ^ z * k = (k:ℝ) ^ 2 * ε⁻¹ ^ z by ring]
      exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith) h0
    exact mul_le_mul h2 h1 (Real.rpow_nonneg (by linarith) _) (by positivity)
  · obtain ⟨Q, hQ, hQs, hQz⟩ := hB d k P hP ε hε hε2
    refine ⟨Q, hQ, hQs, hQz.trans ?_⟩
    rw [min_eq_right hs.le]
    have h1 : plog (k / ε) ^ cb ≤ plog (k / ε) ^ C :=
      Real.rpow_le_rpow_of_exponent_le hPk1 (by rw [hC]; linarith)
    have h0 : 0 ≤ (k:ℝ) * ε⁻¹ ^ (z + 2) := by positivity
    have h2 : Kb * (k * ε⁻¹ ^ (z + 2)) ≤ C * (k * ε⁻¹ ^ z * ε⁻¹ ^ 2) := by
      rw [show (k:ℝ) * ε⁻¹ ^ z * ε⁻¹ ^ 2 = k * ε⁻¹ ^ (z + 2) by ring]
      exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith) h0
    exact mul_le_mul h2 h1 (Real.rpow_nonneg (by linarith) _) (by positivity)

end CapCoreset
end

open CapCoreset
theorem solution (hTE : TerminalEmbeddingLemma) (hDudley : DudleyInequality) (z : ℕ)
    (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * ε⁻¹ ^ z * min (k : ℝ) (ε⁻¹ ^ 2)) * plog (k / ε) ^ C := by
  exact CapCoreset.theorem_9_1 hTE hDudley z hz
