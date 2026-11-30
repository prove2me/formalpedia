-- Prove2me | solution 1 for PriceCapacities.UpperBound.Support.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:33:19.988868+00:00
-- url     : https://prove2.me/submissions/43139631-7350-4e62-a26f-c62accdfc30b

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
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

lemma wsum_neg (W : WSet X) (f : X → ℝ) : wsum (-W) f = - wsum W f := by
  have := wsum_smul (-1) W f
  simpa using this

lemma wsum_sub (W₁ W₂ : WSet X) (f : X → ℝ) :
    wsum (W₁ - W₂) f = wsum W₁ f - wsum W₂ f := by
  rw [sub_eq_add_neg, wsum_add, wsum_neg, ← sub_eq_add_neg]

lemma mass_add (W₁ W₂ : WSet X) : mass (W₁ + W₂) = mass W₁ + mass W₂ := wsum_add _ _ _

lemma mass_sub (W₁ W₂ : WSet X) : mass (W₁ - W₂) = mass W₁ - mass W₂ := wsum_sub _ _ _

lemma mass_smul (a : ℝ) (W : WSet X) : mass (a • W) = a * mass W := wsum_smul _ _ _

end wsum

lemma mass_eq_sum (W : WSet X) : mass W = ∑ x ∈ W.support, W x := by
  simp [mass, wsum]

variable [Nonempty ι]

end CapCoreset
end

section
namespace CapCoreset

open Finset

variable {X : Type*}

lemma wsum_single (x : X) (c : ℝ) (f : X → ℝ) : wsum (Finsupp.single x c) f = c * f x := by
  classical
  rw [wsum_eq_sum_of_subset _ f (s := {x}) Finsupp.support_single_subset]
  simp

lemma mass_single (x : X) (c : ℝ) : mass (Finsupp.single x c) = c := by
  simp [mass, wsum_single]

lemma peel {W B : WSet X} {r : X → ℝ} {a τ : ℝ} (hB : IsBalancedPair W r a B)
    (hW : wsum W r = a * mass W) (hnn : IsNonneg (W - τ • B)) {z : X}
    (hz : z ∈ W.support) (hz0 : (W - τ • B) z = 0) :
    (W - τ • B).support.card < W.support.card ∧
      mass (W - τ • B) = mass W - τ ∧ wsum (W - τ • B) r = a * mass (W - τ • B) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.card_lt_card
    refine ⟨fun w hw => ?_, fun hsub => ?_⟩
    · by_contra hwW
      have h1 : W w = 0 := Finsupp.notMem_support_iff.mp hwW
      have h2 : B w = 0 := Finsupp.notMem_support_iff.mp fun hb => hwW (hB.supp_sub hb)
      exact (Finsupp.mem_support_iff.mp hw) (by simp [h1, h2])
    · exact (Finsupp.mem_support_iff.mp (hsub hz)) hz0
  · rw [mass_sub, mass_smul, hB.mass_eq, mul_one]
  · rw [wsum_sub, wsum_smul, hB.cost_eq, hW, mass_sub, mass_smul, hB.mass_eq]
    ring

theorem balanced_decomposition (r : X → ℝ) (a : ℝ) :
    ∀ (n : ℕ) (W : WSet X), W.support.card = n → IsNonneg W → wsum W r = a * mass W →
      ∃ (L : ℕ) (t : Fin L → ℝ) (B : Fin L → WSet X),
        (∀ s, 0 ≤ t s) ∧ (∀ s, IsBalancedPair W r a (B s)) ∧
          ∑ s, t s = mass W ∧ ∑ s, t s • B s = W := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hcard hW havg

  have recurse : ∀ (B : WSet X) (τ : ℝ) (z : X), 0 ≤ τ → IsBalancedPair W r a B →
      IsNonneg (W - τ • B) → z ∈ W.support → (W - τ • B) z = 0 →
      ∃ (L : ℕ) (t : Fin L → ℝ) (B : Fin L → WSet X),
        (∀ s, 0 ≤ t s) ∧ (∀ s, IsBalancedPair W r a (B s)) ∧
          ∑ s, t s = mass W ∧ ∑ s, t s • B s = W := by
    intro B τ z hτ hB hnn hz hz0
    obtain ⟨hlt, hm, hc⟩ := peel hB havg hnn hz hz0
    obtain ⟨L, t, B', ht, hB', hsum, hW'⟩ :=
      ih _ (hcard ▸ hlt) (W - τ • B) rfl hnn hc
    refine ⟨L + 1, Fin.cons τ t, Fin.cons B B', ?_, ?_, ?_, ?_⟩
    · intro s; refine Fin.cases hτ (fun s => ?_) s; simpa using ht s
    · intro s
      refine Fin.cases hB (fun s => ?_) s
      simp only [Fin.cons_succ]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hB' s
      refine ⟨h1, fun w hw => ?_, h3, h4, h5⟩
      have hw' := h2 hw
      by_contra hwW
      have e1 : W w = 0 := Finsupp.notMem_support_iff.mp hwW
      have e2 : B w = 0 := Finsupp.notMem_support_iff.mp fun hb => hwW (hB.supp_sub hb)
      exact (Finsupp.mem_support_iff.mp hw') (by simp [e1, e2])
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hsum, hm]; ring
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hW']; abel
  by_cases hempty : W.support = ∅
  · refine ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun s => s.elim0, ?_, ?_⟩
    · simp [mass_eq_sum, hempty]
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact (Finsupp.support_eq_empty.mp hempty).symm
  have hne : W.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  have hpos : ∀ x ∈ W.support, 0 < W x := fun x hx =>
    lt_of_le_of_ne (hW x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
  by_cases hex : ∃ x ∈ W.support, r x = a
  ·
    obtain ⟨x, hx, hrx⟩ := hex
    refine recurse (Finsupp.single x 1) (W x) x (hW x) ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ hx ?_
    · intro w; by_cases h : w = x <;> simp [Finsupp.single_apply, h, eq_comm]
    · intro w hw
      rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hw
      rwa [hw]
    · rw [Finsupp.support_single_ne_zero _ one_ne_zero]; simp
    · exact mass_single x 1
    · rw [wsum_single, one_mul, hrx]
    · intro w
      by_cases h : w = x
      · subst h; simp
      · simp [Finsupp.single_apply, Ne.symm h, hW w]
    · simp
  push Not at hex

  have hbelow : ∃ x ∈ W.support, r x < a := by
    by_contra hb
    push Not at hb
    have hlt : ∑ x ∈ W.support, W x * a < ∑ x ∈ W.support, W x * r x :=
      Finset.sum_lt_sum_of_nonempty hne fun x hx =>
        mul_lt_mul_of_pos_left (lt_of_le_of_ne (hb x hx) (Ne.symm (hex x hx))) (hpos x hx)
    rw [← Finset.sum_mul, ← mass_eq_sum] at hlt
    unfold wsum at havg
    linarith [mul_comm a (mass W)]
  have habove : ∃ y ∈ W.support, a < r y := by
    by_contra hb
    push Not at hb
    have hlt : ∑ x ∈ W.support, W x * r x < ∑ x ∈ W.support, W x * a :=
      Finset.sum_lt_sum_of_nonempty hne fun x hx =>
        mul_lt_mul_of_pos_left (lt_of_le_of_ne (hb x hx) (hex x hx)) (hpos x hx)
    rw [← Finset.sum_mul, ← mass_eq_sum] at hlt
    unfold wsum at havg
    linarith [mul_comm a (mass W)]
  obtain ⟨x, hx, hrx⟩ := hbelow
  obtain ⟨y, hy, hry⟩ := habove
  have hxy : x ≠ y := by rintro rfl; linarith
  have hd : 0 < r y - r x := by linarith
  set wx := (r y - a) / (r y - r x) with hwx
  set wy := (a - r x) / (r y - r x) with hwy
  have hwx0 : 0 < wx := div_pos (by linarith) hd
  have hwy0 : 0 < wy := div_pos (by linarith) hd
  set B := Finsupp.single x wx + Finsupp.single y wy with hBdef
  have hBx : B x = wx := by simp [hBdef, Finsupp.single_apply, hxy]
  have hBy : B y = wy := by simp [hBdef, Finsupp.single_apply, hxy, Ne.symm hxy]
  have hBo : ∀ w, w ≠ x → w ≠ y → B w = 0 := fun w h1 h2 => by
    simp [hBdef, Finsupp.single_apply, Ne.symm h1, Ne.symm h2]
  have hBsupp : B.support ⊆ {x, y} := by
    intro w hw
    by_contra hw'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    exact (Finsupp.mem_support_iff.mp hw) (hBo w hw'.1 hw'.2)
  have hBpair : IsBalancedPair W r a B := by
    refine ⟨fun w => ?_, ?_, ?_, ?_, ?_⟩
    · by_cases h1 : w = x
      · rw [h1, hBx]; exact hwx0.le
      · by_cases h2 : w = y
        · rw [h2, hBy]; exact hwy0.le
        · rw [hBo w h1 h2]
    · intro w hw
      have := hBsupp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    · exact (Finset.card_le_card hBsupp).trans (Finset.card_le_two)
    · rw [hBdef, mass_add, mass_single, mass_single, hwx, hwy, ← add_div]
      field_simp; ring
    · rw [hBdef, wsum_add, wsum_single, wsum_single, hwx, hwy]
      field_simp; ring
  set τ := min (W x / wx) (W y / wy) with hτ
  have hτ0 : 0 ≤ τ := le_min (div_nonneg (hW x) hwx0.le) (div_nonneg (hW y) hwy0.le)
  have hnn : IsNonneg (W - τ • B) := by
    intro w
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : w = x
    · subst h1; rw [hBx]
      have := min_le_left (W w / wx) (W y / wy)
      rw [← hτ, le_div_iff₀ hwx0] at this
      linarith
    · by_cases h2 : w = y
      · subst h2; rw [hBy]
        have := min_le_right (W x / wx) (W w / wy)
        rw [← hτ, le_div_iff₀ hwy0] at this
        linarith
      · rw [hBo w h1 h2, mul_zero, sub_zero]; exact hW w
  rcases min_choice (W x / wx) (W y / wy) with hmin | hmin
  · refine recurse B τ x hτ0 hBpair hnn hx ?_
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hBx, hτ, hmin, div_mul_cancel₀ _ hwx0.ne', sub_self]
  · refine recurse B τ y hτ0 hBpair hnn hy ?_
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hBy, hτ, hmin, div_mul_cancel₀ _ hwy0.ne', sub_self]

theorem lemma_4_2 (C : WSet X) (hC : IsNonneg C) (hn : 0 < mass C) (r : X → ℝ) :
    ∃ (L : ℕ) (t : Fin L → ℝ) (B : Fin L → WSet X),
      (∀ s, 0 ≤ t s) ∧ (∀ s, IsBalancedPair C r (wsum C r / mass C) (B s)) ∧
        ∑ s, t s = mass C ∧ ∑ s, (t s / mass C) • B s = (mass C)⁻¹ • C := by
  obtain ⟨L, t, B, ht, hB, hsum, hW⟩ :=
    balanced_decomposition r (wsum C r / mass C) _ C rfl hC (by field_simp)
  refine ⟨L, t, B, ht, hB, hsum, ?_⟩
  rw [← hW, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, div_eq_inv_mul]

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

open CapCoreset
theorem solution {X : Type*} (C : WSet X) (hC : IsNonneg C) (hn : 0 < mass C) (r : X → ℝ) :
    ∃ (L : ℕ) (t : Fin L → ℝ) (B : Fin L → WSet X),
      (∀ s, 0 ≤ t s) ∧ (∀ s, IsBalancedPair C r (wsum C r / mass C) (B s)) ∧
        ∑ s, t s = mass C ∧ ∑ s, (t s / mass C) • B s = (mass C)⁻¹ • C := by
  exact CapCoreset.lemma_4_2 C hC hn r
