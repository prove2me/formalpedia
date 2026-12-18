-- Prove2me | solution 1 for ExplainInfoDesign.box_partition_kd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:12:07.897365+00:00
-- url     : https://prove2.me/submissions/6860c314-5be3-4a43-81c1-1e1878af91ed

import Mathlib
import Definitions.hex_81.hex_6f.Def_ExplainInfoDesign_Rectangular

open MeasureTheory Set

namespace KDPart

open ExplainInfoDesign

def Part {m : ℕ} (Λ : Set (Fin m → ℝ)) {T : Type} (R : T → Set (Fin m → ℝ)) : Prop :=
  (∀ t, IsBox (R t)) ∧ (∀ t, R t ⊆ Λ) ∧ ∀ θ ∈ Λ, ∃! t, θ ∈ R t

def box {m : ℕ} {ι : Type*} (a b : ι → Fin m → ℝ) (i : ι) : Set (Fin m → ℝ) :=
  Set.univ.pi (fun k => Ioc (a i k) (b i k))

lemma part_sum {m : ℕ} (Λ : Set (Fin m → ℝ)) (P : (Fin m → ℝ) → Prop) {T1 T2 : Type}
    (R1 : T1 → Set (Fin m → ℝ)) (R2 : T2 → Set (Fin m → ℝ))
    (h1 : Part (Λ ∩ {x | P x}) R1) (h2 : Part (Λ ∩ {x | ¬ P x}) R2) :
    Part Λ (Sum.elim R1 R2) := by
  obtain ⟨b1, s1, u1⟩ := h1
  obtain ⟨b2, s2, u2⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · rintro (t | t)
    · exact b1 t
    · exact b2 t
  · rintro (t | t)
    · exact (s1 t).trans inter_subset_left
    · exact (s2 t).trans inter_subset_left
  · intro θ hθ
    by_cases hP : P θ
    · obtain ⟨t, ht, hu⟩ := u1 θ ⟨hθ, hP⟩
      refine ⟨Sum.inl t, ht, ?_⟩
      rintro (t' | t') h'
      · simp only [Sum.elim_inl] at h'; rw [hu t' h']
      · exact absurd hP (s2 t' h').2
    · obtain ⟨t, ht, hu⟩ := u2 θ ⟨hθ, hP⟩
      refine ⟨Sum.inr t, ht, ?_⟩
      rintro (t' | t') h'
      · exact absurd (s1 t' h').2 hP
      · simp only [Sum.elim_inr] at h'; rw [hu t' h']

lemma pi_inter_coord {m : ℕ} (I : Fin m → Set ℝ) (k : Fin m) (J : Set ℝ) :
    Set.univ.pi I ∩ {x | x k ∈ J} = Set.univ.pi (Function.update I k (I k ∩ J)) := by
  ext x
  simp only [mem_inter_iff, mem_univ_pi, mem_ofPred_eq]
  constructor
  · rintro ⟨h, hJ⟩ l
    by_cases hl : l = k
    · subst hl; simp only [Function.update_self]; exact ⟨h l, hJ⟩
    · rw [Function.update_of_ne hl]; exact h l
  · intro h
    refine ⟨fun l => ?_, ?_⟩
    · by_cases hl : l = k
      · subst hl; have := h l; simp only [Function.update_self] at this; exact this.1
      · have := h l; rwa [Function.update_of_ne hl] at this
    · have := h k; simp only [Function.update_self] at this; exact this.2

lemma ordConn_update {m : ℕ} (I : Fin m → Set ℝ) (hI : ∀ k, (I k).OrdConnected) (k : Fin m)
    (J : Set ℝ) (hJ : J.OrdConnected) : ∀ l, (Function.update I k (I k ∩ J) l).OrdConnected := by
  intro l
  by_cases hl : l = k
  · subst hl; simp only [Function.update_self]; have := hI l; infer_instance
  · rw [Function.update_of_ne hl]; exact hI l

def slabJ {m : ℕ} (α β : Fin m → ℝ) (k : Fin m) (s : Bool) : Set ℝ :=
  if s then Ioi (β k) else Iic (α k)

lemma slabJ_ordConn {m : ℕ} (α β : Fin m → ℝ) (k : Fin m) (s : Bool) :
    (slabJ α β k s).OrdConnected := by
  unfold slabJ; cases s
  · simp only [Bool.false_eq_true, if_false]; infer_instance
  · simp only [if_true]; infer_instance

lemma slabJ_not {m : ℕ} {α β : Fin m → ℝ} {k : Fin m} {s : Bool} {x : ℝ}
    (hx : x ∈ slabJ α β k s) : x ∉ Ioc (α k) (β k) := by
  unfold slabJ at hx
  cases s
  · simp only [Bool.false_eq_true, if_false, mem_Iic] at hx
    exact fun h => absurd h.1 (not_lt.2 hx)
  · simp only [if_true, mem_Ioi] at hx
    exact fun h => absurd h.2 (not_le.2 hx)

lemma slabJ_cover {m : ℕ} {α β : Fin m → ℝ} {k : Fin m} {x : ℝ}
    (hx : x ∉ Ioc (α k) (β k)) : ∃ s, x ∈ slabJ α β k s := by
  by_cases h : x ≤ α k
  · exact ⟨false, by simp only [slabJ, Bool.false_eq_true, if_false, mem_Iic]; exact h⟩
  · refine ⟨true, ?_⟩
    simp only [slabJ, if_true, mem_Ioi]
    by_contra h'
    exact hx ⟨lt_of_not_ge h, le_of_not_gt h'⟩

lemma slabJ_unique {m : ℕ} {α β : Fin m → ℝ} (hαβ : α ≤ β) {k : Fin m} {s s' : Bool} {x : ℝ}
    (hs : x ∈ slabJ α β k s) (hs' : x ∈ slabJ α β k s') : s = s' := by
  have := hαβ k
  unfold slabJ at hs hs'
  cases s <;> cases s' <;>
    simp only [Bool.false_eq_true, if_false, if_true, mem_Iic, mem_Ioi] at hs hs' ⊢ <;> linarith

def slab {m : ℕ} (I : Fin m → Set ℝ) (α β : Fin m → ℝ) (k : Fin m) (s : Bool) :
    Set (Fin m → ℝ) :=
  {x | x ∈ Set.univ.pi I ∧ (∀ l < k, x l ∈ Ioc (α l) (β l)) ∧ x k ∈ slabJ α β k s}

lemma slab_isBox {m : ℕ} (I : Fin m → Set ℝ) (hI : ∀ k, (I k).OrdConnected) (α β : Fin m → ℝ)
    (k : Fin m) (s : Bool) : IsBox (slab I α β k s) := by
  refine ⟨fun l => if l < k then I l ∩ Ioc (α l) (β l) else if l = k then I l ∩ slabJ α β k s
    else I l, ?_, ?_⟩
  · intro l
    have := hI l
    have := slabJ_ordConn α β k s
    dsimp only
    split_ifs <;> infer_instance
  · ext x
    simp only [slab, mem_ofPred_eq, mem_univ_pi]
    constructor
    · rintro ⟨h, hlt, hJ⟩ l
      split_ifs with h1 h2
      · exact ⟨h l, hlt l h1⟩
      · subst h2; exact ⟨h l, hJ⟩
      · exact h l
    · intro H
      refine ⟨fun l => ?_, fun l hl => ?_, ?_⟩
      · have := H l
        split_ifs at this
        exacts [this.1, this.1, this]
      · have := H l; rw [if_pos hl] at this; exact this.2
      · have := H k; rw [if_neg (lt_irrefl k), if_pos rfl] at this; exact this.2

lemma single {m : ℕ} (I : Fin m → Set ℝ) (hI : ∀ k, (I k).OrdConnected) (α β : Fin m → ℝ)
    (hαβ : α ≤ β) (hsub : Set.univ.pi (fun k => Ioc (α k) (β k)) ⊆ Set.univ.pi I) :
    ∃ (T : Type) (_ : Fintype T) (R : T → Set (Fin m → ℝ)),
      Fintype.card T ≤ 2 * m + 1 ∧ Part (Set.univ.pi I) R ∧
      ∃ t, R t = Set.univ.pi (fun k => Ioc (α k) (β k)) := by
  refine ⟨Option (Fin m × Bool), inferInstance,
    fun t => Option.elim t (Set.univ.pi (fun k => Ioc (α k) (β k))) (fun p => slab I α β p.1 p.2),
    ?_, ⟨?_, ?_, ?_⟩, ⟨none, rfl⟩⟩
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · rintro (_ | ⟨k, s⟩)
    · exact ⟨fun k => Ioc (α k) (β k), fun k => ordConnected_Ioc, rfl⟩
    · exact slab_isBox I hI α β k s
  · rintro (_ | ⟨k, s⟩)
    · exact hsub
    · exact fun x hx => hx.1
  · intro θ hθ
    by_cases hbox : θ ∈ Set.univ.pi (fun k => Ioc (α k) (β k))
    · refine ⟨none, hbox, ?_⟩
      rintro (_ | ⟨k', s'⟩) h'
      · rfl
      · change θ ∈ slab I α β k' s' at h'
        exact absurd (mem_univ_pi.1 hbox k') (slabJ_not h'.2.2)
    · have hex : ∃ l, θ l ∉ Ioc (α l) (β l) := by
        by_contra h
        push Not at h
        exact hbox (mem_univ_pi.2 h)
      obtain ⟨k, hk, hkmin⟩ := WellFounded.has_min wellFounded_lt
        {l | θ l ∉ Ioc (α l) (β l)} hex
      have hlt : ∀ l < k, θ l ∈ Ioc (α l) (β l) := fun l hl => by
        by_contra h; exact hkmin l h hl
      obtain ⟨s, hs⟩ := slabJ_cover hk
      refine ⟨some (k, s), (⟨hθ, hlt, hs⟩ : θ ∈ slab I α β k s), ?_⟩
      rintro (_ | ⟨k', s'⟩) h'
      · exact absurd (mem_univ_pi.1 h' k) hk
      · change θ ∈ slab I α β k' s' at h'
        obtain ⟨_, hlt', hs'⟩ := h'
        rcases lt_trichotomy k' k with h | h | h
        · exact absurd (hlt k' h) (slabJ_not hs')
        · subst h
          have := slabJ_unique hαβ hs hs'
          subst this; rfl
        · exact absurd (hlt' k h) hk

lemma base_le_one {m : ℕ} {ι : Type*} (a b : ι → Fin m → ℝ) (S : Finset ι) (hS : S.card ≤ 1)
    (I : Fin m → Set ℝ) (hI : ∀ k, (I k).OrdConnected)
    (hab : ∀ i ∈ S, a i ≤ b i) (hsub : ∀ i ∈ S, box a b i ⊆ Set.univ.pi I) :
    ∃ (T : Type) (_ : Fintype T) (R : T → Set (Fin m → ℝ)),
      Fintype.card T ≤ max 1 ((2 * m + 1) * S.card) ∧ Part (Set.univ.pi I) R ∧
      ∀ i ∈ S, ∃ t, R t = box a b i := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    refine ⟨Unit, inferInstance, fun _ => Set.univ.pi I, by simp,
      ⟨fun _ => ⟨I, hI, rfl⟩, fun _ => subset_rfl, fun θ hθ => ⟨(), hθ, fun _ _ => rfl⟩⟩,
      by simp⟩
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    obtain ⟨T, f, R, h1, h2, t, ht⟩ :=
      single I hI (a i) (b i) (hab i (by simp)) (hsub i (by simp))
    refine ⟨T, f, R, ?_, h2, ?_⟩
    · rw [Finset.card_singleton, mul_one]; exact h1.trans (le_max_right _ _)
    · intro j hj
      rw [Finset.mem_singleton] at hj
      subst hj
      exact ⟨t, ht⟩

theorem kd {m : ℕ} {ι : Type*} (g : ι → Fin m → ℤ) (a b : ι → Fin m → ℝ) :
    ∀ (n : ℕ) (S : Finset ι), S.card ≤ n → ∀ (I : Fin m → Set ℝ), (∀ k, (I k).OrdConnected) →
    (∀ i ∈ S, a i ≤ b i) → (∀ i ∈ S, box a b i ⊆ Set.univ.pi I) → Set.InjOn g S →
    (∀ i ∈ S, ∀ j ∈ S, ∀ k : Fin m, g i k < g j k → b i k ≤ a j k) →
    ∃ (T : Type) (_ : Fintype T) (R : T → Set (Fin m → ℝ)),
      Fintype.card T ≤ max 1 ((2 * m + 1) * S.card) ∧ Part (Set.univ.pi I) R ∧
      ∀ i ∈ S, ∃ t, R t = box a b i := by
  intro n
  induction n with
  | zero =>
    intro S hS I hI hab hsub _ _
    exact base_le_one a b S (by omega) I hI hab hsub
  | succ n ih =>
    intro S hS I hI hab hsub hinj hsep
    by_cases h1 : S.card ≤ 1
    · exact base_le_one a b S h1 I hI hab hsub
    push Not at h1
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h1
    have hg : g i ≠ g j := fun h => hij (hinj hi hj h)
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hg
    have hne : S.Nonempty := ⟨i, hi⟩
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S (fun i => g i k) hne
    let S1 := S.filter (fun i => g i k = g i0 k)
    let S2 := S.filter (fun i => ¬ g i k = g i0 k)
    have hS1ne : S1.Nonempty := ⟨i0, Finset.mem_filter.2 ⟨hi0, rfl⟩⟩
    have hS2ne : S2.Nonempty := by
      by_cases hgi : g i k = g i0 k
      · exact ⟨j, Finset.mem_filter.2 ⟨hj, fun h => hk (hgi.trans h.symm)⟩⟩
      · exact ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
    have hcard : S1.card + S2.card = S.card := Finset.card_filter_add_card_filter_not _
    have h1pos := hS1ne.card_pos
    have h2pos := hS2ne.card_pos
    obtain ⟨i1, hi1, hmax⟩ := Finset.exists_max_image S1 (fun i => b i k) hS1ne
    have hS2a : ∀ j ∈ S2, b i1 k ≤ a j k := by
      intro j hj
      rw [Finset.mem_filter] at hj hi1
      apply hsep i1 hi1.1 j hj.1 k
      rw [hi1.2]
      exact lt_of_le_of_ne (hmin j hj.1) (Ne.symm hj.2)
    have hsubS1 : S1 ⊆ S := Finset.filter_subset _ _
    have hsubS2 : S2 ⊆ S := Finset.filter_subset _ _
    have e1 : Set.univ.pi I ∩ {x | x k ≤ b i1 k} =
        Set.univ.pi (Function.update I k (I k ∩ Iic (b i1 k))) := pi_inter_coord I k (Iic (b i1 k))
    have e2 : Set.univ.pi I ∩ {x | ¬ x k ≤ b i1 k} =
        Set.univ.pi (Function.update I k (I k ∩ Ioi (b i1 k))) := by
      simp only [not_le]; exact pi_inter_coord I k (Ioi (b i1 k))
    obtain ⟨T1, f1, R1, hc1, hp1, hb1⟩ := ih S1 (by omega) _
      (ordConn_update I hI k _ ordConnected_Iic) (fun i hi => hab i (hsubS1 hi))
      (by
        intro i hi x hx
        rw [← e1]
        refine ⟨hsub i (hsubS1 hi) hx, ?_⟩
        exact ((mem_univ_pi.1 hx k).2).trans (hmax i hi))
      (hinj.mono hsubS1) (fun i hi j hj => hsep i (hsubS1 hi) j (hsubS1 hj))
    obtain ⟨T2, f2, R2, hc2, hp2, hb2⟩ := ih S2 (by omega) _
      (ordConn_update I hI k _ ordConnected_Ioi) (fun i hi => hab i (hsubS2 hi))
      (by
        intro i hi x hx
        rw [← e2]
        refine ⟨hsub i (hsubS2 hi) hx, ?_⟩
        exact not_le.2 ((hS2a i hi).trans_lt (mem_univ_pi.1 hx k).1))
      (hinj.mono hsubS2) (fun i hi j hj => hsep i (hsubS2 hi) j (hsubS2 hj))
    have hp1' : Part (Set.univ.pi I ∩ {x | x k ≤ b i1 k}) R1 := by rw [e1]; exact hp1
    have hp2' : Part (Set.univ.pi I ∩ {x | ¬ x k ≤ b i1 k}) R2 := by rw [e2]; exact hp2
    refine ⟨T1 ⊕ T2, inferInstance, Sum.elim R1 R2, ?_,
      part_sum _ (fun x => x k ≤ b i1 k) R1 R2 hp1' hp2', ?_⟩
    · have q1 : 1 ≤ (2 * m + 1) * S1.card := Nat.mul_pos (by omega) h1pos
      have q2 : 1 ≤ (2 * m + 1) * S2.card := Nat.mul_pos (by omega) h2pos
      rw [max_eq_right q1] at hc1
      rw [max_eq_right q2] at hc2
      rw [Fintype.card_sum]
      refine le_trans ?_ (le_max_right _ _)
      rw [← hcard, mul_add]
      omega
    · intro l hl
      by_cases hgl : g l k = g i0 k
      · obtain ⟨t, ht⟩ := hb1 l (Finset.mem_filter.2 ⟨hl, hgl⟩)
        exact ⟨Sum.inl t, ht⟩
      · obtain ⟨t, ht⟩ := hb2 l (Finset.mem_filter.2 ⟨hl, hgl⟩)
        exact ⟨Sum.inr t, ht⟩

end KDPart

open ExplainInfoDesign in
theorem solution (m : ℕ) (hm : 1 ≤ m) {ι : Type*} (S : Finset ι) (a b : ι → Fin m → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ a i) (hab : ∀ i ∈ S, a i ≤ b i) (h1 : ∀ i ∈ S, b i ≤ 1)
    (g : ι → Fin m → ℤ) (hinj : Set.InjOn g S)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, ∀ k : Fin m, g i k < g j k → b i k ≤ a j k) :
    ∃ (N : ℕ) (R : Fin N → Set (Fin m → ℝ)), N ≤ max 1 ((2 * m + 1) * S.card) ∧
      (∀ j, IsBox (R j)) ∧ (∀ j, R j ⊆ cube m) ∧ (∀ θ ∈ cube m, ∃! j, θ ∈ R j) ∧
      ∀ i ∈ S, ∃ j, R j = Set.univ.pi (fun k => Ioc (a i k) (b i k)) := by
  have hcube : cube m = Set.univ.pi (fun _ : Fin m => Icc (0 : ℝ) 1) := by
    rw [Set.pi_univ_Icc]; rfl
  obtain ⟨T, f, R, hc, ⟨hbox, hsub, huniq⟩, hmem⟩ := KDPart.kd g a b S.card S le_rfl
    (fun _ => Icc (0 : ℝ) 1) (fun _ => ordConnected_Icc) hab
    (by
      intro i hi x hx
      unfold KDPart.box at hx
      rw [mem_univ_pi] at hx ⊢
      intro k
      exact ⟨(h0 i hi k).trans (hx k).1.le, (hx k).2.trans (h1 i hi k)⟩)
    hinj hsep
  let e := Fintype.equivFin T
  refine ⟨Fintype.card T, fun j => R (e.symm j), hc, fun j => hbox _, ?_, ?_, ?_⟩
  · intro j; rw [hcube]; exact hsub _
  · intro θ hθ
    rw [hcube] at hθ
    obtain ⟨t, ht, hu⟩ := huniq θ hθ
    refine ⟨e t, by simpa using ht, fun j hj => ?_⟩
    have := hu _ hj
    rw [← this]; simp
  · intro i hi
    obtain ⟨t, ht⟩ := hmem i hi
    exact ⟨e t, by simpa [KDPart.box] using ht⟩
