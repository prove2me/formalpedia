-- Prove2me | solution 1 for SeymourMFMC.Binary.theorem_mengerian_iff_no_Q6_minor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:26:22.41428+00:00
-- url     : https://prove2.me/submissions/efee75f1-5f7a-4dcd-9e1b-ec8b98a6a7ba

import Mathlib
import Definitions.hex_d1.hex_26.Def_SeymourMFMC_Binary_IsClutter
import Definitions.hex_59.hex_66.Def_SeymourMFMC_Binary_IsBinary
import Definitions.hex_56.hex_77.Def_SeymourMFMC_Binary_IsMengerian
import Definitions.hex_ac.hex_aa.Def_SeymourMFMC_Binary_HasQ6Minor
import Theorems.hex_2e.hex_94.Thm_SeymourMFMC_Binary_key_infinite
import Theorems.hex_9c.hex_07.Thm_SeymourMFMC_Binary_minor_of_mengerian
import Theorems.hex_30.hex_2d.Thm_SeymourMFMC_Binary_Q6_not_mengerian

namespace SeymourMFMC.Binary

section Q6TCommon
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Minimal members of a family. -/
private def qtMins (F : Finset (Finset α)) : Finset (Finset α) :=
  F.filter (fun A => ∀ A' ∈ F, A' ⊆ A → A' = A)

private lemma qt_mem_mins {F : Finset (Finset α)} {A : Finset α} :
    A ∈ qtMins F ↔ A ∈ F ∧ ∀ A' ∈ F, A' ⊆ A → A' = A := Finset.mem_filter

private lemma qt_contraction_eq (L : Finset (Finset α)) (Z : Finset α) :
    contraction L Z = qtMins (L.image (· \ Z)) := rfl

/-- Image of a family under an embedding. -/
private def qtImg (g : α ↪ β) (N : Finset (Finset α)) : Finset (Finset β) :=
  N.image (fun A => A.map g)

private lemma qt_mem_img {g : α ↪ β} {N : Finset (Finset α)} {Y : Finset β} :
    Y ∈ qtImg g N ↔ ∃ A ∈ N, A.map g = Y := Finset.mem_image

private lemma qt_img_injective (g : α ↪ β) {N N' : Finset (Finset α)}
    (h : qtImg g N = qtImg g N') : N = N' := by
  ext A
  constructor
  · intro hA
    have : A.map g ∈ qtImg g N' := h ▸ qt_mem_img.2 ⟨A, hA, rfl⟩
    obtain ⟨A', hA', he⟩ := qt_mem_img.1 this
    rw [Finset.map_injective g he] at hA'
    exact hA'
  · intro hA
    have : A.map g ∈ qtImg g N := h.symm ▸ qt_mem_img.2 ⟨A, hA, rfl⟩
    obtain ⟨A', hA', he⟩ := qt_mem_img.1 this
    rw [Finset.map_injective g he] at hA'
    exact hA'

private lemma qt_mins_img (g : α ↪ β) (F : Finset (Finset α)) :
    qtMins (qtImg g F) = qtImg g (qtMins F) := by
  ext Y
  constructor
  · intro h
    obtain ⟨hY, hmin⟩ := qt_mem_mins.1 h
    obtain ⟨A, hA, rfl⟩ := qt_mem_img.1 hY
    refine qt_mem_img.2 ⟨A, qt_mem_mins.2 ⟨hA, fun A' hA' hsub => ?_⟩, rfl⟩
    have := hmin (A'.map g) (qt_mem_img.2 ⟨A', hA', rfl⟩) (Finset.map_subset_map.2 hsub)
    exact Finset.map_injective g this
  · intro h
    obtain ⟨A, hA, rfl⟩ := qt_mem_img.1 h
    rw [qt_mem_mins] at hA
    refine qt_mem_mins.2 ⟨qt_mem_img.2 ⟨A, hA.1, rfl⟩, fun Y' hY' hsub => ?_⟩
    obtain ⟨A', hA', rfl⟩ := qt_mem_img.1 hY'
    rw [hA.2 A' hA' (Finset.map_subset_map.1 hsub)]

private lemma qt_map_sdiff (g : α ↪ β) (A : Finset α) (Z : Finset β) :
    A.map g \ Z = (A \ Z.preimage g g.injective.injOn).map g := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_preimage]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hz⟩
    exact ⟨a, ⟨ha, hz⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hz⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hz⟩

private lemma qt_contraction_img (g : α ↪ β) (N : Finset (Finset α)) (Z : Finset β) :
    contraction (qtImg g N) Z =
      qtImg g (contraction N (Z.preimage g g.injective.injOn)) := by
  rw [qt_contraction_eq, qt_contraction_eq, ← qt_mins_img]
  congr 1
  unfold qtImg
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext A
  exact qt_map_sdiff g A Z

private lemma qt_deletion_img (g : α ↪ β) (N : Finset (Finset α)) (Z : Finset β) :
    deletion (qtImg g N) Z = qtImg g (deletion N (Z.preimage g g.injective.injOn)) := by
  ext Y
  simp only [deletion, Finset.mem_filter, qt_mem_img]
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hd⟩
    refine ⟨A, ⟨hA, ?_⟩, rfl⟩
    rw [Finset.disjoint_left] at hd ⊢
    intro a ha hz
    rw [Finset.mem_preimage] at hz
    exact hd (Finset.mem_map_of_mem g ha) hz
  · rintro ⟨A, ⟨hA, hd⟩, rfl⟩
    refine ⟨⟨A, hA, rfl⟩, ?_⟩
    rw [Finset.disjoint_left] at hd ⊢
    intro y hy hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hy
    exact hd ha (Finset.mem_preimage.2 hz)

private lemma qt_minor_tail {L N : Finset (Finset α)} (h : IsMinor N L) (Z : Finset α) :
    IsMinor (deletion N Z) L ∧ IsMinor (contraction N Z) L :=
  ⟨Relation.ReflTransGen.tail h ⟨Z, Or.inl rfl⟩, Relation.ReflTransGen.tail h ⟨Z, Or.inr rfl⟩⟩

private lemma qt_minor_img (g : α ↪ β) {N : Finset (Finset α)} {M : Finset (Finset β)}
    (h : IsMinor M (qtImg g N)) : ∃ N', IsMinor N' N ∧ M = qtImg g N' := by
  induction h with
  | refl => exact ⟨N, Relation.ReflTransGen.refl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨N', hN', rfl⟩ := ih
    obtain ⟨Z, rfl | rfl⟩ := hstep
    · exact ⟨_, (qt_minor_tail hN' _).1, qt_deletion_img g N' Z⟩
    · exact ⟨_, (qt_minor_tail hN' _).2, qt_contraction_img g N' Z⟩

private lemma qt_minor_sub {L N : Finset (Finset α)} (h : IsMinor N L) :
    ∀ A ∈ N, A ⊆ ground L := by
  induction h with
  | refl =>
    intro A hA
    exact Finset.le_sup (f := id) hA
  | tail _ hstep ih =>
    obtain ⟨Z, rfl | rfl⟩ := hstep
    · intro A hA
      exact ih A (Finset.mem_filter.1 hA).1
    · intro A hA
      rw [qt_contraction_eq, qt_mem_mins, Finset.mem_image] at hA
      obtain ⟨A₀, hA₀, rfl⟩ := hA.1
      exact Finset.sdiff_subset.trans (ih A₀ hA₀)

end Q6TCommon


section Q6TMain
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private lemma qt_mem_ground {L : Finset (Finset α)} {x : α} :
    x ∈ ground L ↔ ∃ A ∈ L, x ∈ A := by
  simp [ground, Finset.mem_sup]

private lemma qt_map_preimage (g : α ↪ β) (S : Finset β) (h : ∀ y ∈ S, ∃ a, g a = y) :
    (S.preimage g g.injective.injOn).map g = S := by
  ext y
  simp only [Finset.mem_map, Finset.mem_preimage]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hy
    obtain ⟨a, rfl⟩ := h y hy
    exact ⟨a, hy, rfl⟩

private lemma qt_meets_img (g : α ↪ β) (K : Finset (Finset α)) (B : Finset α) :
    Meets (qtImg g K) (B.map g) ↔ Meets K B := by
  unfold Meets
  constructor
  · intro h A hA
    have := h (A.map g) (qt_mem_img.2 ⟨A, hA, rfl⟩)
    rw [← Finset.map_inter] at this
    exact Finset.map_nonempty.1 this
  · intro h Y hY
    obtain ⟨A, hA, rfl⟩ := qt_mem_img.1 hY
    rw [← Finset.map_inter]
    exact Finset.map_nonempty.2 (h A hA)

private lemma qt_ground_img (g : α ↪ β) (K : Finset (Finset α)) {y : β}
    (hy : y ∈ ground (qtImg g K)) : ∃ a ∈ ground K, g a = y := by
  obtain ⟨Y, hY, hyY⟩ := qt_mem_ground.1 hy
  obtain ⟨A, hA, rfl⟩ := qt_mem_img.1 hY
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hyY
  exact ⟨a, qt_mem_ground.2 ⟨A, hA, ha⟩, rfl⟩

private lemma qt_blocker_img (g : α ↪ β) (K : Finset (Finset α)) :
    blocker (qtImg g K) = qtImg g (blocker K) := by
  ext Y
  constructor
  · intro hY
    simp only [blocker, Finset.mem_filter, Finset.mem_powerset] at hY
    obtain ⟨hYG, hYM, hYmin⟩ := hY
    have hYr : ∀ y ∈ Y, ∃ a, g a = y := fun y hy => by
      obtain ⟨a, _, ha⟩ := qt_ground_img g K (hYG hy)
      exact ⟨a, ha⟩
    set B := Y.preimage g g.injective.injOn with hBdef
    have hYB : B.map g = Y := qt_map_preimage g Y hYr
    refine qt_mem_img.2 ⟨B, ?_, hYB⟩
    simp only [blocker, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      have hgy : g a ∈ Y := Finset.mem_preimage.1 ha
      obtain ⟨a', ha', he⟩ := qt_ground_img g K (hYG hgy)
      rw [g.injective he] at ha'
      exact ha'
    · rw [← qt_meets_img g, hYB]
      exact hYM
    · intro B' hB' hM
      rw [Finset.mem_ssubsets] at hB'
      apply hYmin (B'.map g)
      · rw [Finset.mem_ssubsets, ← hYB]
        exact Finset.map_ssubset_map.2 hB'
      · exact (qt_meets_img g K B').2 hM
  · intro hY
    obtain ⟨B, hB, rfl⟩ := qt_mem_img.1 hY
    simp only [blocker, Finset.mem_filter, Finset.mem_powerset] at hB ⊢
    obtain ⟨hBG, hBM, hBmin⟩ := hB
    refine ⟨?_, (qt_meets_img g K B).2 hBM, ?_⟩
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hy
      obtain ⟨A, hA, haA⟩ := qt_mem_ground.1 (hBG ha)
      exact qt_mem_ground.2 ⟨A.map g, qt_mem_img.2 ⟨A, hA, rfl⟩, Finset.mem_map_of_mem g haA⟩
    · intro Y' hY' hM
      rw [Finset.mem_ssubsets] at hY'
      have hYr : ∀ y ∈ Y', ∃ a, g a = y := fun y hy => by
        obtain ⟨a, _, ha⟩ := Finset.mem_map.1 (hY'.subset hy)
        exact ⟨a, ha⟩
      have hYB := qt_map_preimage g Y' hYr
      rw [← hYB] at hY' hM
      apply hBmin (Y'.preimage g g.injective.injOn)
      · rw [Finset.mem_ssubsets]
        exact Finset.map_ssubset_map.1 hY'
      · exact (qt_meets_img g K _).1 hM

private lemma qt_clutter_img (g : α ↪ β) {L : Finset (Finset α)} (hL : IsClutter L) :
    IsClutter (qtImg g L) := by
  intro A' hA' B' hB' hsub
  obtain ⟨A, hA, rfl⟩ := qt_mem_img.1 hA'
  obtain ⟨B, hB, rfl⟩ := qt_mem_img.1 hB'
  rw [hL A hA B hB (Finset.map_subset_map.1 hsub)]

private lemma qt_binary_img (g : α ↪ β) {L : Finset (Finset α)} (hbin : IsBinary L) :
    IsBinary (qtImg g L) := by
  intro A' hA' B' hB'
  rw [qt_blocker_img] at hB'
  obtain ⟨A, hA, rfl⟩ := qt_mem_img.1 hA'
  obtain ⟨B, hB, rfl⟩ := qt_mem_img.1 hB'
  rw [← Finset.map_inter, Finset.card_map]
  exact hbin A hA B hB

private lemma qt_mengerian_of_img (g : α ↪ β) (K : Finset (Finset α))
    (h : IsMengerian (qtImg g K)) : IsMengerian K := by
  rcases h with h | h
  · left
    have hmem : (∅ : Finset β) ∈ qtImg g K := by rw [h]; exact Finset.mem_singleton_self _
    obtain ⟨A0, hA0, hA0e⟩ := qt_mem_img.1 hmem
    ext A
    simp only [Finset.mem_singleton]
    constructor
    · intro hA
      have : A.map g ∈ qtImg g K := qt_mem_img.2 ⟨A, hA, rfl⟩
      rw [h, Finset.mem_singleton] at this
      exact Finset.map_eq_empty.1 this
    · rintro rfl
      rwa [Finset.map_eq_empty.1 hA0e] at hA0
  · right
    intro w
    classical
    let w' : β → ℕ := fun b => if hb : ∃ a, g a = b then w hb.choose else 0
    have hw' : ∀ a, w' (g a) = w a := by
      intro a
      have hb : ∃ a', g a' = g a := ⟨a, rfl⟩
      simp only [w', dif_pos hb]
      rw [g.injective hb.choose_spec]
    obtain ⟨q', hq', B', hB', hsum, hmin⟩ := h w'
    have hinj : Set.InjOn (fun A : Finset α => A.map g) (K : Set (Finset α)) :=
      fun A _ B _ h => Finset.map_injective g h
    refine ⟨fun A => q' (A.map g), ?_, ?_⟩
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := qt_mem_ground.1 hx
      have hgx : g x ∈ ground (qtImg g K) :=
        qt_mem_ground.2 ⟨A.map g, qt_mem_img.2 ⟨A, hA, rfl⟩, Finset.mem_map_of_mem g hxA⟩
      have hfil : (qtImg g K).filter (fun A' => g x ∈ A') =
          (K.filter (fun A => x ∈ A)).image (fun A => A.map g) := by
        ext Y
        simp only [Finset.mem_filter, Finset.mem_image, qtImg]
        constructor
        · rintro ⟨⟨A, hA, rfl⟩, hx⟩
          exact ⟨A, ⟨hA, (Finset.mem_map' g).1 hx⟩, rfl⟩
        · rintro ⟨A, ⟨hA, hx⟩, rfl⟩
          exact ⟨⟨A, hA, rfl⟩, (Finset.mem_map' g).2 hx⟩
      have h1 := hq' (g x) hgx
      rw [hfil, Finset.sum_image (fun A hA B hB h => hinj (Finset.mem_filter.1 hA).1
        (Finset.mem_filter.1 hB).1 h), hw'] at h1
      exact h1
    · rw [qt_blocker_img] at hB'
      obtain ⟨B, hB, rfl⟩ := qt_mem_img.1 hB'
      have hsumB : ∀ B0 : Finset α, ∑ y ∈ B0.map g, w' y = ∑ a ∈ B0, w a := by
        intro B0
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl (fun a _ => hw' a)
      refine ⟨B, hB, ?_, ?_⟩
      · rw [← hsumB, ← hsum]
        exact (Finset.sum_image (fun A hA B hB h => hinj hA hB h)).symm
      · intro B2 hB2
        rw [← hsumB, ← hsumB]
        apply hmin
        rw [qt_blocker_img]
        exact qt_mem_img.2 ⟨B2, hB2, rfl⟩

private lemma qt_Q6_cover : ∀ k : Fin 6, ∃ A ∈ Q6, k ∈ A := by decide

private lemma qt_noQ6_img (g : α ↪ β) (L : Finset (Finset α)) (hQ : ¬ HasQ6Minor L) :
    ¬ HasQ6Minor (qtImg g L) := by
  rintro ⟨M, hM, f, hf⟩
  obtain ⟨N', hN', rfl⟩ := qt_minor_img g hM
  have hrange : ∀ k, ∃ a, g a = f k := by
    intro k
    obtain ⟨A, hA, hk⟩ := qt_Q6_cover k
    have hmem : A.map f ∈ qtImg g N' := by
      rw [hf]
      exact Finset.mem_image_of_mem _ hA
    obtain ⟨A', _, he⟩ := qt_mem_img.1 hmem
    have : f k ∈ A'.map g := by
      rw [he]
      exact Finset.mem_map_of_mem f hk
    obtain ⟨a, _, ha⟩ := Finset.mem_map.1 this
    exact ⟨a, ha⟩
  choose f0 hf0 using hrange
  have hf0inj : Function.Injective f0 := fun k l h => f.injective (by rw [← hf0, ← hf0, h])
  let f' : Fin 6 ↪ α := ⟨f0, hf0inj⟩
  apply hQ
  refine ⟨N', hN', f', qt_img_injective g ?_⟩
  rw [hf]
  unfold qtImg
  rw [Finset.image_image]
  congr 1
  funext A
  simp only [Function.comp, Finset.map_map]
  congr 1
  ext k
  simp [f', hf0]

end Q6TMain

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α))
    (hL : IsClutter L) (hbin : IsBinary L) :
    IsMengerian L ↔ ¬ HasQ6Minor L := by
  constructor
  · rintro hM ⟨L', hminor, f, rfl⟩
    have h1 := minor_of_mengerian L _ hL hM hminor
    exact Q6_not_mengerian (qt_mengerian_of_img f Q6 h1)
  · intro hQ
    let g : α ↪ α ⊕ ℕ := Function.Embedding.inl
    exact qt_mengerian_of_img g L
      (key_infinite (qtImg g L) (qt_clutter_img g hL) (qt_binary_img g hbin) (qt_noQ6_img g L hQ))

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α))
    (hL : IsClutter L) (hbin : IsBinary L) :
    IsMengerian L ↔ ¬ HasQ6Minor L := by
  exact SeymourMFMC.Binary.solution_inner L hL hbin
