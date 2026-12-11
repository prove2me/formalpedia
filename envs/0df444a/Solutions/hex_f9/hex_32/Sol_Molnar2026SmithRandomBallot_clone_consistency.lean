-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.clone_consistency
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:46:03.410828+00:00
-- url     : https://prove2.me/submissions/4c5792bb-74ad-49a9-ba3c-66cab660d7d0

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

open Molnar2026SmithRandomBallot

namespace MolnarAux_clone_consistency

variable {α : Type*} [DecidableEq α]

theorem prefers_mem_left {l : List α} {x y : α} (h : Prefers l x y) : x ∈ l := by
  by_contra hx
  have h1 := List.idxOf_eq_length_iff.mpr hx
  have h2 := List.idxOf_le_length (l := l) (a := y)
  have h3 := h.2
  omega

theorem prefers_asymm {l : List α} {x y : α} (h : Prefers l x y) : ¬ Prefers l y x := by
  intro h'
  have h1 := h.2
  have h2 := h'.2
  omega

theorem prefers_ne {l : List α} {x y : α} (h : Prefers l x y) : x ≠ y := by
  rintro rfl
  exact lt_irrefl _ h.2

theorem prefers_total {l : List α} {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    Prefers l x y ∨ Prefers l y x := by
  have hne : l.idxOf x ≠ l.idxOf y := fun h => hxy ((List.idxOf_inj hx).mp h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨hy, h⟩
  · exact Or.inr ⟨hx, h⟩

theorem prefers_trans {l : List α} {x y z : α} (h1 : Prefers l x y) (h2 : Prefers l y z) :
    Prefers l x z := ⟨h2.1, lt_trans h1.2 h2.2⟩

theorem support_add_le {n : ℕ} (R : Profile α n) (x y : α) :
    support R x y + support R y x ≤ n := by
  unfold support
  rw [← Finset.card_union_of_disjoint]
  · calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  · rw [Finset.disjoint_filter]
    intro i _ h
    exact prefers_asymm h

theorem support_add_eq {n : ℕ} {A : Finset α} {R : Profile α n} (hR : IsProfileOn A R) {x y : α}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) : support R x y + support R y x = n := by
  unfold support
  rw [← Finset.card_union_of_disjoint]
  · have : (Finset.univ.filter fun i => Prefers (R i) x y) ∪
        (Finset.univ.filter fun i => Prefers (R i) y x) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hxi : x ∈ R i := by have := (hR i).2; rw [← this] at hx; exact List.mem_toFinset.mp hx
      have hyi : y ∈ R i := by have := (hR i).2; rw [← this] at hy; exact List.mem_toFinset.mp hy
      exact prefers_total hxi hyi hxy
    rw [this]; simp
  · rw [Finset.disjoint_filter]
    intro i _ h
    exact prefers_asymm h

theorem beats_asymm {n : ℕ} {R : Profile α n} {x y : α} (h : Beats R x y) : ¬ Beats R y x :=
  fun h' => lt_asymm h h'

theorem dominant_nested {n : ℕ} (R : Profile α n) {A D₁ D₂ : Finset α} (h₁ : IsDominant R A D₁)
    (h₂ : IsDominant R A D₂) : D₁ ⊆ D₂ ∨ D₂ ⊆ D₁ := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h12, h21⟩ := h
  obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.mp h12
  obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.mp h21
  have b1 : Beats R x y := h₁.2.2 x hx1 y (h₂.2.1 hy2) hy1
  have b2 : Beats R y x := h₂.2.2 y hy2 x (h₁.2.1 hx1) hx2
  exact beats_asymm b1 b2

theorem smith_subset_of_dominant {n : ℕ} (R : Profile α n) {A D : Finset α}
    (hD : IsDominant R A D) : smith R A ⊆ D := by
  intro x hx
  rw [smith, Finset.mem_filter] at hx
  exact hx.2 D (Finset.mem_powerset.mpr hD.2.1) hD

theorem smith_subset {n : ℕ} (R : Profile α n) (A : Finset α) : smith R A ⊆ A := by
  intro x hx
  rw [smith, Finset.mem_filter] at hx
  exact hx.1

theorem dominant_self {n : ℕ} (R : Profile α n) {A : Finset α} (hA : A.Nonempty) :
    IsDominant R A A :=
  ⟨hA, Finset.Subset.refl _, fun _ _ _ hy hny => absurd hy hny⟩

theorem smith_dominant {n : ℕ} (R : Profile α n) {A : Finset α} (hA : A.Nonempty) :
    IsDominant R A (smith R A) := by
  have hne : ((A.powerset).filter (fun D => IsDominant R A D)).Nonempty :=
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), dominant_self R hA⟩⟩
  obtain ⟨D₀, hD₀, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter] at hD₀
  have hle : ∀ D, IsDominant R A D → D₀ ⊆ D := by
    intro D hD
    rcases dominant_nested R hD₀.2 hD with h | h
    · exact h
    · have hc := hmin D (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD.2.1, hD⟩)
      rw [Finset.eq_of_subset_of_card_le h hc]
  have heq : smith R A = D₀ := by
    apply Finset.Subset.antisymm (smith_subset_of_dominant R hD₀.2)
    intro x hx
    rw [smith, Finset.mem_filter]
    exact ⟨hD₀.2.2.1 hx, fun D _ hD => hle D hD hx⟩
  rw [heq]
  exact hD₀.2

theorem smith_nonempty {n : ℕ} (R : Profile α n) {A : Finset α} (hA : A.Nonempty) :
    (smith R A).Nonempty := (smith_dominant R hA).1

theorem mem_ballot {n : ℕ} {A : Finset α} {R : Profile α n} (hR : IsProfileOn A R) (i : Fin n)
    {x : α} : x ∈ R i ↔ x ∈ A := by
  rw [← (hR i).2, List.mem_toFinset]

theorem top_mem {l : List α} {S : Finset α} {x : α} (h : top l S = some x) : x ∈ S ∧ x ∈ l := by
  unfold top at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  exact ⟨by simpa using h1, h2⟩

theorem top_exists {l : List α} {S : Finset α} (h : ∃ x ∈ l, x ∈ S) : ∃ y, top l S = some y := by
  unfold top
  obtain ⟨x, hx, hxS⟩ := h
  have : (l.find? (fun x => decide (x ∈ S))).isSome := by
    rw [List.find?_isSome]
    exact ⟨x, hx, by simpa using hxS⟩
  exact Option.isSome_iff_exists.mp this

theorem top_prefers {l : List α} {S : Finset α} {x y : α} (h : top l S = some x) (hy : y ∈ S)
    (hyl : y ∈ l) (hne : y ≠ x) : Prefers l x y := by
  unfold top at h
  obtain ⟨hpx, as, bs, hl, has⟩ := List.find?_eq_some_iff_append.mp h
  have hxas : x ∉ as := fun hm => by
    have := has x hm
    simp at this hpx
    exact this hpx
  have hyas : y ∉ as := fun hm => by
    have := has y hm
    simp at this
    exact this hy
  refine ⟨hyl, ?_⟩
  rw [hl, List.idxOf_append_of_notMem hxas, List.idxOf_append_of_notMem hyas, List.idxOf_cons_self,
    List.idxOf_cons_ne _ (Ne.symm hne)]
  omega

theorem top_eq_some_iff {l : List α} {S : Finset α} {x : α} :
    top l S = some x ↔ x ∈ S ∧ x ∈ l ∧ ∀ y ∈ S, y ∈ l → y ≠ x → Prefers l x y := by
  constructor
  · intro h
    exact ⟨(top_mem h).1, (top_mem h).2, fun y hy hyl hne => top_prefers h hy hyl hne⟩
  · rintro ⟨hxS, hxl, hall⟩
    obtain ⟨z, hz⟩ := top_exists ⟨x, hxl, hxS⟩
    by_cases hzx : z = x
    · rw [hz, hzx]
    · exfalso
      have h1 := top_prefers hz hxS hxl (Ne.symm hzx)
      have h2 := hall z (top_mem hz).1 (top_mem hz).2 hzx
      exact prefers_asymm h1 h2

theorem sum_topCount {n : ℕ} {A : Finset α} {R : Profile α n} (S : Finset α) (hS : S ⊆ A)
    (hex : ∀ i, ∃ y, top (R i) S = some y) : ∑ x ∈ A, topCount R S x = n := by
  unfold topCount
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin n, ∑ x ∈ A, (if top (R i) S = some x then 1 else 0) = 1 := by
    intro i
    obtain ⟨y, hy⟩ := hex i
    have hyA : y ∈ A := hS (top_mem hy).1
    rw [hy]
    simp [hyA]
  simp [h1]

theorem top_exists_of_profile {n : ℕ} {A : Finset α} {R : Profile α n} (hR : IsProfileOn A R)
    {S : Finset α} (hS : S ⊆ A) (hne : S.Nonempty) (i : Fin n) : ∃ y, top (R i) S = some y := by
  obtain ⟨x, hx⟩ := hne
  exact top_exists ⟨x, (mem_ballot hR i).mpr (hS hx), hx⟩

theorem srb_eq_zero_of_not_mem {n : ℕ} (R : Profile α n) (A : Finset α) {x : α}
    (hx : x ∉ smith R A) : srb R A x = 0 := by
  unfold srb topCount
  have : (Finset.univ.filter fun i => top (R i) (smith R A) = some x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ h
    exact hx (top_mem h).1
  rw [this]
  simp

theorem topCount_le {n : ℕ} (R : Profile α n) (S : Finset α) (x : α) : topCount R S x ≤ n := by
  unfold topCount
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

theorem prefers_cons {a : α} {t : List α} {x y : α} :
    Prefers (a :: t) x y ↔ (a = x ∧ y ≠ x ∧ y ∈ t) ∨ (a ≠ x ∧ a ≠ y ∧ Prefers t x y) := by
  unfold Prefers
  by_cases hax : a = x
  · subst hax
    by_cases hya : y = a
    · subst hya
      simp
    · have hay : a ≠ y := fun h => hya h.symm
      simp [List.idxOf_cons_ne _ hay, hya]
  · by_cases hay : a = y
    · subst hay
      simp [hax]
    · have hya : y ≠ a := fun h => hay h.symm
      simp [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay, hax, hay, hya]

theorem prefers_filter (p : α → Bool) {l : List α} {x y : α} (hx : p x = true) (hy : p y = true) :
    Prefers (l.filter p) x y ↔ Prefers l x y := by
  induction l with
  | nil => simp [Prefers]
  | cons a t ih =>
    by_cases hpa : p a = true
    · rw [List.filter_cons_of_pos hpa, prefers_cons, prefers_cons, ih]
      simp [List.mem_filter, hy]
    · rw [List.filter_cons_of_neg hpa, ih, prefers_cons]
      have hax : a ≠ x := fun h => hpa (h ▸ hx)
      have hay : a ≠ y := fun h => hpa (h ▸ hy)
      simp [hax, hay]

theorem prefers_restrict {n : ℕ} (R : Profile α n) {B : Finset α} {x y : α} (hx : x ∈ B)
    (hy : y ∈ B) (i : Fin n) : Prefers (restrict R B i) x y ↔ Prefers (R i) x y := by
  unfold restrict
  exact prefers_filter _ (by simpa using hx) (by simpa using hy)

theorem support_restrict {n : ℕ} (R : Profile α n) {B : Finset α} {x y : α} (hx : x ∈ B)
    (hy : y ∈ B) : support (restrict R B) x y = support R x y := by
  unfold support
  congr 1
  apply Finset.filter_congr
  intro i _
  exact prefers_restrict R hx hy i

theorem beats_restrict {n : ℕ} (R : Profile α n) {B : Finset α} {x y : α} (hx : x ∈ B)
    (hy : y ∈ B) : Beats (restrict R B) x y ↔ Beats R x y := by
  unfold Beats
  rw [support_restrict R hx hy, support_restrict R hy hx]

theorem top_restrict {n : ℕ} (R : Profile α n) {B S : Finset α} (hS : S ⊆ B) (i : Fin n) :
    top (restrict R B i) S = top (R i) S := by
  unfold top restrict
  rw [List.find?_filter]
  congr 1
  funext x
  by_cases hx : x ∈ S
  · simp [hx, hS hx]
  · simp [hx]

theorem topCount_restrict {n : ℕ} (R : Profile α n) {B S : Finset α} (hS : S ⊆ B) (x : α) :
    topCount (restrict R B) S x = topCount R S x := by
  unfold topCount
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [top_restrict R hS i]

theorem srb_nonneg {n : ℕ} (R : Profile α n) (A : Finset α) (x : α) : 0 ≤ srb R A x := by
  unfold srb
  positivity

theorem srb_isLottery' {n : ℕ} {A : Finset α} {R : Profile α n} (hn : 0 < n)
    (hA : A.Nonempty) (hR : IsProfileOn A R) : IsLottery A (srb R A) := by
  refine ⟨fun x => srb_nonneg R A x, fun x hx => ?_, ?_⟩
  · exact srb_eq_zero_of_not_mem R A (fun h => hx (smith_subset R A h))
  · unfold srb
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_topCount (smith R A) (smith_subset R A)
      (fun i => top_exists_of_profile hR (smith_subset R A) (smith_nonempty R hA) i)]
    have : (n : ℚ) ≠ 0 := by positivity
    exact div_self this

theorem sum_ite_top {n : ℕ} (R : Profile α n) (S : Finset α) (u : α → ℚ) (x : α) :
    (∑ j : Fin n, if top (R j) S = some x then u x else 0) = (topCount R S x : ℚ) * u x := by
  unfold topCount
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem expUtil_srb {n : ℕ} (A : Finset α) (R : Profile α n) (u : α → ℚ) :
    expUtil A u (srb R A) =
      (∑ j : Fin n, ∑ x ∈ A, if top (R j) (smith R A) = some x then u x else 0) / n := by
  unfold expUtil srb
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_ite_top]
  ring

theorem sum_top_eq {A S : Finset α} (hS : S ⊆ A) {l : List α} {a : α} (h : top l S = some a)
    (u : α → ℚ) : (∑ x ∈ A, if top l S = some x then u x else 0) = u a := by
  rw [h]
  have : a ∈ A := hS (top_mem h).1
  simp [this]

theorem beats_total {n : ℕ} {A : Finset α} {R : Profile α n} (hn : Odd n) (hR : IsProfileOn A R)
    {a b : α} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : Beats R a b ∨ Beats R b a := by
  have h := support_add_eq hR ha hb hab
  unfold Beats
  obtain ⟨k, hk⟩ := hn
  omega

theorem remove_outsider {n : ℕ} {A : Finset α} {R : Profile α n}
    (hA : A.Nonempty) {d : α} (hd : d ∉ smith R A) :
    smith (restrict R (A.erase d)) (A.erase d) = smith R A ∧
      ∀ y, srb (restrict R (A.erase d)) (A.erase d) y = srb R A y := by
  have hSA := smith_subset R A
  have hSB : smith R A ⊆ A.erase d :=
    fun x hx => Finset.mem_erase.mpr ⟨fun h => hd (h ▸ hx), hSA hx⟩
  have hSdom := smith_dominant R hA
  have hBne : (A.erase d).Nonempty := (hSdom.1).mono hSB
  have hdom1 : IsDominant (restrict R (A.erase d)) (A.erase d) (smith R A) := by
    refine ⟨hSdom.1, hSB, fun x hx y hy hyS => ?_⟩
    rw [beats_restrict R (hSB hx) hy]
    exact hSdom.2.2 x hx y (Finset.mem_of_mem_erase hy) hyS
  have hsub1 := smith_subset_of_dominant _ hdom1
  have hTdom := smith_dominant (restrict R (A.erase d)) hBne
  have hdom2 : IsDominant R A (smith (restrict R (A.erase d)) (A.erase d)) := by
    refine ⟨hTdom.1, fun x hx => Finset.mem_of_mem_erase (hTdom.2.1 hx), fun x hx y hy hyT => ?_⟩
    by_cases hyd : y = d
    · subst hyd
      exact hSdom.2.2 x (hsub1 hx) y hy hd
    · have hyB : y ∈ A.erase d := Finset.mem_erase.mpr ⟨hyd, hy⟩
      exact (beats_restrict R (hTdom.2.1 hx) hyB).mp (hTdom.2.2 x hx y hyB hyT)
  have heq : smith (restrict R (A.erase d)) (A.erase d) = smith R A :=
    Finset.Subset.antisymm hsub1 (smith_subset_of_dominant _ hdom2)
  refine ⟨heq, fun y => ?_⟩
  unfold srb
  rw [heq, topCount_restrict R hSB]

theorem card_fin_filter (n : ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (Finset.univ.filter fun i : Fin n => q i.val).card = ((Finset.range n).filter q).card := by
  rw [Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if q i then 1 else 0) n]

theorem card_fin_Ico (N a b : ℕ) (hb : b ≤ N) :
    (Finset.univ.filter fun i : Fin N => a ≤ i.val ∧ i.val < b).card = b - a := by
  rw [card_fin_filter N (fun i => a ≤ i ∧ i < b)]
  have : (Finset.range N).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem prefers_three {x y z u v : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Prefers [x, y, z] u v ↔ (u = x ∧ v = y) ∨ (u = x ∧ v = z) ∨ (u = y ∧ v = z) := by
  rw [prefers_cons, prefers_cons, prefers_cons]
  have hnil : ¬ Prefers ([] : List α) u v := fun h => by simpa using h.1
  constructor
  · rintro (⟨rfl, -, hv⟩ | ⟨-, -, h⟩)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [List.mem_singleton] at hv
        exact Or.inr (Or.inl ⟨rfl, hv⟩)
    · rcases h with ⟨rfl, -, hv⟩ | ⟨-, -, h⟩
      · rw [List.mem_singleton] at hv
        exact Or.inr (Or.inr ⟨rfl, hv⟩)
      · rcases h with ⟨-, -, hv⟩ | ⟨-, -, h⟩
        · exact absurd hv List.not_mem_nil
        · exact absurd h hnil
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hxy.symm, by simp⟩
    · exact Or.inl ⟨rfl, hxz.symm, by simp⟩
    · exact Or.inr ⟨hxy, hxz, Or.inl ⟨rfl, hyz.symm, by simp⟩⟩

theorem represents_three {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (u : α → ℚ)
    (h1 : u y < u x) (h2 : u z < u y) : Represents [x, y, z] u := by
  intro p q hpq
  rcases (prefers_three hxy hyz hxz).mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · exact lt_trans h2 h1
  · exact h2

theorem support_five {n k : ℕ} (hk : 1 ≤ k) (hnk : n = 2 * k + 1) (R : Profile α n)
    (l0 l1 l2 l3 l4 : List α)
    (h0 : ∀ i : Fin n, i.val = 0 → R i = l0) (h1 : ∀ i : Fin n, i.val = 1 → R i = l1)
    (h2 : ∀ i : Fin n, i.val = 2 → R i = l2)
    (h3 : ∀ i : Fin n, 3 ≤ i.val → i.val < k + 2 → R i = l3)
    (h4 : ∀ i : Fin n, k + 2 ≤ i.val → R i = l4) (x y : α) :
    support R x y = (if Prefers l0 x y then 1 else 0) + (if Prefers l1 x y then 1 else 0) +
      (if Prefers l2 x y then 1 else 0) + (k - 1) * (if Prefers l3 x y then 1 else 0) +
      (k - 1) * (if Prefers l4 x y then 1 else 0) := by
  subst hnk
  unfold support
  rw [Finset.card_filter]
  let g : ℕ → ℕ := fun m => if m = 0 then (if Prefers l0 x y then 1 else 0)
    else if m = 1 then (if Prefers l1 x y then 1 else 0)
    else if m = 2 then (if Prefers l2 x y then 1 else 0)
    else if m < k + 2 then (if Prefers l3 x y then 1 else 0)
    else (if Prefers l4 x y then 1 else 0)
  have hg : ∀ i : Fin (2 * k + 1), (if Prefers (R i) x y then 1 else 0) = g i.val := by
    intro i
    by_cases c0 : i.val = 0
    · simp [g, c0, h0 i c0]
    · by_cases c1 : i.val = 1
      · simp [g, c1, h1 i c1]
      · by_cases c2 : i.val = 2
        · simp [g, c2, h2 i c2]
        · by_cases c3 : i.val < k + 2
          · simp [g, c0, c1, c2, c3, h3 i (by omega) c3]
          · simp [g, c0, c1, c2, c3, h4 i (by omega)]
  rw [Finset.sum_congr rfl (fun i _ => hg i), Fin.sum_univ_eq_sum_range g (2 * k + 1),
    ← Finset.sum_range_add_sum_Ico g (show 3 ≤ 2 * k + 1 by omega),
    ← Finset.sum_Ico_consecutive g (show 3 ≤ k + 2 by omega) (show k + 2 ≤ 2 * k + 1 by omega)]
  have e1 : ∑ m ∈ Finset.range 3, g m = (if Prefers l0 x y then 1 else 0) +
      (if Prefers l1 x y then 1 else 0) + (if Prefers l2 x y then 1 else 0) := by
    simp [Finset.sum_range_succ, g]
  have e2 : ∑ m ∈ Finset.Ico 3 (k + 2), g m = (k - 1) * (if Prefers l3 x y then 1 else 0) := by
    have hc : ∀ m ∈ Finset.Ico 3 (k + 2), g m = (if Prefers l3 x y then 1 else 0) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      simp only [g]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hm.2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
      show k + 2 - 3 = k - 1 by omega]
  have e3 : ∑ m ∈ Finset.Ico (k + 2) (2 * k + 1), g m =
      (k - 1) * (if Prefers l4 x y then 1 else 0) := by
    have hc : ∀ m ∈ Finset.Ico (k + 2) (2 * k + 1), g m = (if Prefers l4 x y then 1 else 0) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      simp only [g]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
      show 2 * k + 1 - (k + 2) = k - 1 by omega]
  rw [e1, e2, e3]
  ring

theorem expUtil_three {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (u p : α → ℚ) :
    expUtil {a, b, c} u p = u a * p a + u b * p b + u c * p c := by
  unfold expUtil
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  ring

theorem lottery_three {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {p : α → ℚ}
    (hp : IsLottery {a, b, c} p) : p a + p b + p c = 1 := by
  have h := hp.2.2
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at h
  linarith

theorem head_of_prefers_next {ρ : List α} (hnd : ρ.Nodup) {x : α} (hx : x ∈ ρ)
    (h : Prefers ρ (ρ.next x hx) x) : ρ.head? = some (ρ.next x hx) := by
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
  have hnext := List.next_getElem ρ hnd s hs
  rw [hnext] at h ⊢
  have hlt := h.2
  rw [hnd.idxOf_getElem, hnd.idxOf_getElem] at hlt
  have hs1 : s + 1 = ρ.length := by
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at hlt
    omega
  have e : (s + 1) % ρ.length = 0 := by rw [hs1, Nat.mod_self]
  rw [getElem_congr_idx e, List.head?_eq_getElem?, List.getElem?_eq_getElem]

theorem next_ne_self {ρ : List α} (hnd : ρ.Nodup) (hlen : 2 ≤ ρ.length) {x : α} (hx : x ∈ ρ) :
    ρ.next x hx ≠ x := by
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
  rw [List.next_getElem ρ hnd s hs]
  intro h
  have h2 := (hnd.getElem_inj_iff).mp h
  by_cases hs1 : s + 1 < ρ.length
  · rw [Nat.mod_eq_of_lt hs1] at h2
    omega
  · have : s + 1 = ρ.length := by omega
    rw [this, Nat.mod_self] at h2
    omega

theorem prefers_append {l₁ l₂ : List α} {x y : α} :
    Prefers (l₁ ++ l₂) x y ↔
      (x ∈ l₁ ∧ y ∉ l₁ ∧ y ∈ l₂) ∨ Prefers l₁ x y ∨ (x ∉ l₁ ∧ y ∉ l₁ ∧ Prefers l₂ x y) := by
  unfold Prefers
  by_cases hx : x ∈ l₁
  · have hxlt := List.idxOf_lt_length_of_mem hx
    by_cases hy : y ∈ l₁
    · rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_mem hy]
      constructor
      · rintro ⟨_, h⟩
        exact Or.inr (Or.inl ⟨hy, h⟩)
      · rintro (⟨_, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
        · exact absurd hy h
        · exact ⟨List.mem_append_left _ hy, h⟩
        · exact absurd hx h
    · rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_notMem hy]
      constructor
      · rintro ⟨h, _⟩
        rcases List.mem_append.mp h with h | h
        · exact absurd h hy
        · exact Or.inl ⟨hx, hy, h⟩
      · rintro (⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact ⟨List.mem_append_right _ h, by omega⟩
        · exact absurd h hy
        · exact absurd hx h
  · have hxeq := List.idxOf_eq_length_iff.mpr hx
    by_cases hy : y ∈ l₁
    · have hylt := List.idxOf_lt_length_of_mem hy
      rw [List.idxOf_append_of_notMem hx, List.idxOf_append_of_mem hy]
      constructor
      · rintro ⟨_, h⟩
        omega
      · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩)
        · exact absurd h hx
        · omega
        · exact absurd hy h
    · rw [List.idxOf_append_of_notMem hx, List.idxOf_append_of_notMem hy]
      constructor
      · rintro ⟨h, h'⟩
        rcases List.mem_append.mp h with h | h
        · exact absurd h hy
        · exact Or.inr (Or.inr ⟨hx, hy, h, by omega⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h, h'⟩)
        · exact absurd h hx
        · exact absurd h hy
        · exact ⟨List.mem_append_right _ h, by omega⟩

theorem prefers_block_BB {p q L : List α} {c y y' : α} (hyL : y ∉ L) (hy'L : y' ∉ L)
    (hcy : c ≠ y) (hcy' : c ≠ y') :
    Prefers (p ++ (L ++ q)) y y' ↔ Prefers (p ++ c :: q) y y' := by
  have n1 : ¬ Prefers L y y' := fun h => hy'L h.1
  have hy'c : y' ≠ c := fun h => hcy' h.symm
  rw [prefers_append (l₁ := p) (l₂ := L ++ q), prefers_append (l₁ := L),
    prefers_append (l₁ := p) (l₂ := c :: q), prefers_cons]
  simp only [List.mem_append, List.mem_cons, hyL, hy'L, n1, hcy, hcy', hy'c, ne_eq,
    not_false_eq_true, false_and, and_false, false_or, or_false, true_and, and_true,
    not_true_eq_false]

theorem prefers_block_BC {p q L : List α} {c y z : α} (hyL : y ∉ L) (hzL : z ∈ L)
    (hzp : z ∉ p) (hcp : c ∉ p) (hcy : c ≠ y) :
    Prefers (p ++ (L ++ q)) y z ↔ Prefers (p ++ c :: q) y c := by
  have n1 : ¬ Prefers p y z := fun h => hzp h.1
  have n2 : ¬ Prefers p y c := fun h => hcp h.1
  have n3 : ¬ Prefers L y z := fun h => hyL (prefers_mem_left h)
  rw [prefers_append (l₁ := p) (l₂ := L ++ q), prefers_append (l₁ := L),
    prefers_append (l₁ := p) (l₂ := c :: q), prefers_cons]
  simp only [List.mem_append, List.mem_cons, hyL, hzL, hzp, hcp, n1, n2, n3, hcy, ne_eq,
    not_false_eq_true, false_and, and_false, false_or, or_false, true_and, and_true,
    not_true_eq_false, true_or]

theorem prefers_block_CB {p q L : List α} {c y z : α} (hyL : y ∉ L) (hzL : z ∈ L)
    (hzp : z ∉ p) (hcp : c ∉ p) (hyc : y ≠ c) :
    Prefers (p ++ (L ++ q)) z y ↔ Prefers (p ++ c :: q) c y := by
  have n1 : ¬ Prefers p z y := fun h => hzp (prefers_mem_left h)
  have n2 : ¬ Prefers p c y := fun h => hcp (prefers_mem_left h)
  have n3 : ¬ Prefers L z y := fun h => hyL h.1
  rw [prefers_append (l₁ := p) (l₂ := L ++ q), prefers_append (l₁ := L),
    prefers_append (l₁ := p) (l₂ := c :: q), prefers_cons]
  simp only [List.mem_append, List.mem_cons, hyL, hzL, hzp, hcp, n1, n2, n3, hyc, ne_eq,
    not_false_eq_true, false_and, and_false, false_or, or_false, true_and, and_true,
    not_true_eq_false, true_or]

end MolnarAux_clone_consistency

open MolnarAux_clone_consistency

theorem solution {α : Type*} [DecidableEq α] {n : ℕ} {A C : Finset α} {R R' : Profile α n}
    {c : α} (hn : Odd n) (hR : IsProfileOn A R) (hc : c ∈ A) (hC : C.Nonempty)
    (hCA : Disjoint C (A.erase c))
    (hR' : ∀ i, ∃ p q L : List α, R i = p ++ c :: q ∧ R' i = p ++ L ++ q ∧ L.Nodup ∧
      L.toFinset = C) :
    (∀ y ∈ A, y ≠ c → srb R' (A.erase c ∪ C) y = srb R A y) ∧
      ∑ z ∈ C, srb R' (A.erase c ∪ C) z = srb R A c := by
  classical
  have hnpos : 0 < n := hn.pos
  have hA : A.Nonempty := ⟨c, hc⟩
  have hcB : c ∉ A.erase c := Finset.notMem_erase c A
  have hBC : ∀ w ∈ A.erase c, w ∉ C := fun w hw hwC => Finset.disjoint_left.mp hCA hwC hw
  have hvoter : ∀ i, IsRanking (A.erase c ∪ C) (R' i) ∧
      (∀ y y', y ∈ A.erase c → y' ∈ A.erase c → (Prefers (R' i) y y' ↔ Prefers (R i) y y')) ∧
      (∀ y z, y ∈ A.erase c → z ∈ C → (Prefers (R' i) y z ↔ Prefers (R i) y c)) ∧
      (∀ y z, y ∈ A.erase c → z ∈ C → (Prefers (R' i) z y ↔ Prefers (R i) c y)) := by
    intro i
    obtain ⟨p, q, L, hRi, hR'i, hLnd, hLC⟩ := hR' i
    have hnd := (hR i).1
    have hfs := (hR i).2
    rw [hRi] at hnd hfs
    have hmemA : ∀ w, w ∈ p ++ c :: q ↔ w ∈ A := fun w => by rw [← hfs, List.mem_toFinset]
    obtain ⟨hpnd, hcqnd, hdisj⟩ := List.nodup_append.mp hnd
    have hcq : c ∉ q := (List.nodup_cons.mp hcqnd).1
    have hqnd : q.Nodup := (List.nodup_cons.mp hcqnd).2
    have hcp : c ∉ p := fun h => hdisj c h c List.mem_cons_self rfl
    have hpq : ∀ w ∈ p, w ∉ q := fun w hw hwq => hdisj w hw w (List.mem_cons_of_mem _ hwq) rfl
    have hpB : ∀ w ∈ p, w ∈ A.erase c := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hcp (h ▸ hw), (hmemA w).mp (List.mem_append_left _ hw)⟩
    have hqB : ∀ w ∈ q, w ∈ A.erase c := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hcq (h ▸ hw),
        (hmemA w).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hw))⟩
    have hBpq : ∀ w ∈ A.erase c, w ∈ p ∨ w ∈ q := by
      intro w hw
      have h1 := Finset.mem_erase.mp hw
      rcases List.mem_append.mp ((hmemA w).mpr h1.2) with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h h1.1
        · exact Or.inr h
    have hLmem : ∀ w, w ∈ L ↔ w ∈ C := fun w => by rw [← hLC, List.mem_toFinset]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hR'i]
      constructor
      · rw [List.append_assoc, List.nodup_append]
        refine ⟨hpnd, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hLnd, hqnd, fun a ha b hb hab => ?_⟩
          exact hBC b (hqB b hb) (hab ▸ (hLmem a).mp ha)
        · intro a ha b hb hab
          rcases List.mem_append.mp hb with h | h
          · exact hBC a (hpB a ha) (hab ▸ (hLmem b).mp h)
          · exact hpq a ha (hab ▸ h)
      · ext w
        simp only [List.mem_toFinset, List.mem_append, Finset.mem_union, hLmem]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl (hpB w h)
          · exact Or.inr h
          · exact Or.inl (hqB w h)
        · rintro (h | h)
          · rcases hBpq w h with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
          · exact Or.inl (Or.inr h)
    · intro y y' hy hy'
      rw [hRi, hR'i, List.append_assoc]
      exact prefers_block_BB (fun h => hBC y hy ((hLmem y).mp h))
        (fun h => hBC y' hy' ((hLmem y').mp h)) (fun h => hcB (h ▸ hy)) (fun h => hcB (h ▸ hy'))
    · intro y z hy hz
      rw [hRi, hR'i, List.append_assoc]
      exact prefers_block_BC (fun h => hBC y hy ((hLmem y).mp h)) ((hLmem z).mpr hz)
        (fun h => hBC z (hpB z h) hz) hcp (fun h => hcB (h ▸ hy))
    · intro y z hy hz
      rw [hRi, hR'i, List.append_assoc]
      exact prefers_block_CB (fun h => hBC y hy ((hLmem y).mp h)) ((hLmem z).mpr hz)
        (fun h => hBC z (hpB z h) hz) hcp (fun h => hcB (h ▸ hy))
  have hR'prof : IsProfileOn (A.erase c ∪ C) R' := fun i => (hvoter i).1
  have hsB : ∀ y y', y ∈ A.erase c → y' ∈ A.erase c → support R' y y' = support R y y' := by
    intro y y' hy hy'
    unfold support
    congr 1
    apply Finset.filter_congr
    intro i _
    exact (hvoter i).2.1 y y' hy hy'
  have hsBC : ∀ y z, y ∈ A.erase c → z ∈ C → support R' y z = support R y c := by
    intro y z hy hz
    unfold support
    congr 1
    apply Finset.filter_congr
    intro i _
    exact (hvoter i).2.2.1 y z hy hz
  have hsCB : ∀ y z, y ∈ A.erase c → z ∈ C → support R' z y = support R c y := by
    intro y z hy hz
    unfold support
    congr 1
    apply Finset.filter_congr
    intro i _
    exact (hvoter i).2.2.2 y z hy hz
  have hbB : ∀ y y', y ∈ A.erase c → y' ∈ A.erase c → (Beats R' y y' ↔ Beats R y y') := by
    intro y y' hy hy'
    unfold Beats
    rw [hsB y y' hy hy', hsB y' y hy' hy]
  have hbBC : ∀ y z, y ∈ A.erase c → z ∈ C → (Beats R' y z ↔ Beats R y c) := by
    intro y z hy hz
    unfold Beats
    rw [hsBC y z hy hz, hsCB y z hy hz]
  have hbCB : ∀ y z, y ∈ A.erase c → z ∈ C → (Beats R' z y ↔ Beats R c y) := by
    intro y z hy hz
    unfold Beats
    rw [hsBC y z hy hz, hsCB y z hy hz]
  have hA' : (A.erase c ∪ C).Nonempty := hC.mono Finset.subset_union_right
  have hSdom := smith_dominant R hA
  have hS'dom := smith_dominant R' hA'
  have hSA := smith_subset R A
  have hS'A' := smith_subset R' (A.erase c ∪ C)
  -- (a) the Smith set of R' is contained in the lift of the Smith set of R
  have hdomA : IsDominant R' (A.erase c ∪ C) ((A.erase c ∪ C).filter
      (fun w => (w ∈ A.erase c ∧ w ∈ smith R A) ∨ (w ∈ C ∧ c ∈ smith R A))) := by
    refine ⟨?_, Finset.filter_subset _ _, ?_⟩
    · obtain ⟨w, hw⟩ := hSdom.1
      by_cases hwc : w = c
      · obtain ⟨z, hz⟩ := hC
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hz, Or.inr ⟨hz, hwc ▸ hw⟩⟩⟩
      · have hwB : w ∈ A.erase c := Finset.mem_erase.mpr ⟨hwc, hSA hw⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hwB, Or.inl ⟨hwB, hw⟩⟩⟩
    · intro w hw v hv hvD
      rw [Finset.mem_filter] at hw
      have hvD' : ¬ ((v ∈ A.erase c ∧ v ∈ smith R A) ∨ (v ∈ C ∧ c ∈ smith R A)) :=
        fun h => hvD (Finset.mem_filter.mpr ⟨hv, h⟩)
      rw [not_or] at hvD'
      rcases hw.2 with ⟨hwB, hwS⟩ | ⟨hwC, hcS⟩
      · rcases Finset.mem_union.mp hv with hvB | hvC
        · have hvS : v ∉ smith R A := fun h => hvD'.1 ⟨hvB, h⟩
          exact (hbB w v hwB hvB).mpr (hSdom.2.2 w hwS v (Finset.mem_of_mem_erase hvB) hvS)
        · have hcS : c ∉ smith R A := fun h => hvD'.2 ⟨hvC, h⟩
          exact (hbBC w v hwB hvC).mpr (hSdom.2.2 w hwS c hc hcS)
      · rcases Finset.mem_union.mp hv with hvB | hvC
        · have hvS : v ∉ smith R A := fun h => hvD'.1 ⟨hvB, h⟩
          exact (hbCB v w hvB hwC).mpr (hSdom.2.2 c hcS v (Finset.mem_of_mem_erase hvB) hvS)
        · exact absurd ⟨hvC, hcS⟩ hvD'.2
  have hsubA := smith_subset_of_dominant R' hdomA
  have a1 : ∀ y, y ∈ smith R' (A.erase c ∪ C) → y ∈ A.erase c → y ∈ smith R A := by
    intro y hy hyB
    rcases (Finset.mem_filter.mp (hsubA hy)).2 with h | h
    · exact h.2
    · exact absurd h.1 (hBC y hyB)
  have a2 : ∀ z, z ∈ smith R' (A.erase c ∪ C) → z ∈ C → c ∈ smith R A := by
    intro z hz hzC
    rcases (Finset.mem_filter.mp (hsubA hz)).2 with h | h
    · exact absurd hzC (hBC z h.1)
    · exact h.2
  -- (b) the Smith set of R is contained in the projection of the Smith set of R'
  have hdomB : IsDominant R A (A.filter
      (fun w => (w ∈ A.erase c ∧ w ∈ smith R' (A.erase c ∪ C)) ∨
        (w = c ∧ ∃ z ∈ C, z ∈ smith R' (A.erase c ∪ C)))) := by
    refine ⟨?_, Finset.filter_subset _ _, ?_⟩
    · obtain ⟨w, hw⟩ := hS'dom.1
      rcases Finset.mem_union.mp (hS'A' hw) with hwB | hwC
      · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hwB, Or.inl ⟨hwB, hw⟩⟩⟩
      · exact ⟨c, Finset.mem_filter.mpr ⟨hc, Or.inr ⟨rfl, w, hwC, hw⟩⟩⟩
    · intro w hw v hv hvD
      rw [Finset.mem_filter] at hw
      have hvD' : ¬ ((v ∈ A.erase c ∧ v ∈ smith R' (A.erase c ∪ C)) ∨
          (v = c ∧ ∃ z ∈ C, z ∈ smith R' (A.erase c ∪ C))) :=
        fun h => hvD (Finset.mem_filter.mpr ⟨hv, h⟩)
      rw [not_or] at hvD'
      rcases hw.2 with ⟨hwB, hwS⟩ | ⟨hwc, z, hzC, hzS⟩
      · by_cases hvc : v = c
        · obtain ⟨z₀, hz₀⟩ := hC
          have hz₀S : z₀ ∉ smith R' (A.erase c ∪ C) := fun h => hvD'.2 ⟨hvc, z₀, hz₀, h⟩
          rw [hvc]
          exact (hbBC w z₀ hwB hz₀).mp
            (hS'dom.2.2 w hwS z₀ (Finset.mem_union_right _ hz₀) hz₀S)
        · have hvB : v ∈ A.erase c := Finset.mem_erase.mpr ⟨hvc, hv⟩
          have hvS : v ∉ smith R' (A.erase c ∪ C) := fun h => hvD'.1 ⟨hvB, h⟩
          exact (hbB w v hwB hvB).mp (hS'dom.2.2 w hwS v (Finset.mem_union_left _ hvB) hvS)
      · have hvc : v ≠ c := fun h => hvD'.2 ⟨h, z, hzC, hzS⟩
        have hvB : v ∈ A.erase c := Finset.mem_erase.mpr ⟨hvc, hv⟩
        have hvS : v ∉ smith R' (A.erase c ∪ C) := fun h => hvD'.1 ⟨hvB, h⟩
        rw [hwc]
        exact (hbCB v z hvB hzC).mp (hS'dom.2.2 z hzS v (Finset.mem_union_left _ hvB) hvS)
  have hsubB := smith_subset_of_dominant R hdomB
  have b1 : ∀ y, y ∈ smith R A → y ∈ A.erase c → y ∈ smith R' (A.erase c ∪ C) := by
    intro y hy hyB
    rcases (Finset.mem_filter.mp (hsubB hy)).2 with h | h
    · exact h.2
    · exact absurd (h.1 ▸ hyB) hcB
  have b2 : c ∈ smith R A → ∃ z ∈ C, z ∈ smith R' (A.erase c ∪ C) := by
    intro hcS
    rcases (Finset.mem_filter.mp (hsubB hcS)).2 with h | h
    · exact absurd h.1 hcB
    · exact h.2
  -- tops of candidates other than c
  have htop : ∀ i y, y ∈ A.erase c →
      (top (R' i) (smith R' (A.erase c ∪ C)) = some y ↔ top (R i) (smith R A) = some y) := by
    intro i y hy
    have hyA : y ∈ A := Finset.mem_of_mem_erase hy
    rw [top_eq_some_iff, top_eq_some_iff]
    constructor
    · rintro ⟨hyS', _, hall⟩
      refine ⟨a1 y hyS' hy, (mem_ballot hR i).mpr hyA, fun w hw _ hwy => ?_⟩
      by_cases hwc : w = c
      · rw [hwc] at hw ⊢
        obtain ⟨z, hzC, hzS'⟩ := b2 hw
        have h1 := hall z hzS' ((mem_ballot hR'prof i).mpr (Finset.mem_union_right _ hzC))
          (fun h => hBC y hy (h ▸ hzC))
        exact ((hvoter i).2.2.1 y z hy hzC).mp h1
      · have hwB : w ∈ A.erase c := Finset.mem_erase.mpr ⟨hwc, hSA hw⟩
        have h1 := hall w (b1 w hw hwB)
          ((mem_ballot hR'prof i).mpr (Finset.mem_union_left _ hwB)) hwy
        exact ((hvoter i).2.1 y w hy hwB).mp h1
    · rintro ⟨hyS, _, hall⟩
      refine ⟨b1 y hyS hy, (mem_ballot hR'prof i).mpr (Finset.mem_union_left _ hy),
        fun w hw _ hwy => ?_⟩
      rcases Finset.mem_union.mp (hS'A' hw) with hwB | hwC
      · have h1 := hall w (a1 w hw hwB)
          ((mem_ballot hR i).mpr (Finset.mem_of_mem_erase hwB)) hwy
        exact ((hvoter i).2.1 y w hy hwB).mpr h1
      · have hcS := a2 w hw hwC
        have h1 := hall c hcS ((mem_ballot hR i).mpr hc) (fun h => hcB (h ▸ hy))
        exact ((hvoter i).2.2.1 y w hy hwC).mpr h1
  have hsrbB : ∀ y, y ∈ A.erase c → srb R' (A.erase c ∪ C) y = srb R A y := by
    intro y hy
    have hcount : topCount R' (smith R' (A.erase c ∪ C)) y = topCount R (smith R A) y := by
      unfold topCount
      congr 1
      apply Finset.filter_congr
      intro i _
      exact htop i y hy
    unfold srb
    rw [hcount]
  refine ⟨fun y hy hyc => hsrbB y (Finset.mem_erase.mpr ⟨hyc, hy⟩), ?_⟩
  have hl := (srb_isLottery' hnpos hA hR).2.2
  have hl' := (srb_isLottery' hnpos hA' hR'prof).2.2
  rw [Finset.sum_union hCA.symm, Finset.sum_congr rfl (fun y hy => hsrbB y hy)] at hl'
  rw [← Finset.add_sum_erase A (srb R A) hc] at hl
  linarith
