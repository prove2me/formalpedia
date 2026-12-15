-- Prove2me | solution 1 for Erdos1182.greedy_isContained
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:57:08.403455+00:00
-- url     : https://prove2.me/submissions/1733d727-8de3-4ff4-877c-4c1b41be5b2a

import Mathlib

open Finset
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
theorem solution (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj]
    (rank : V → ℕ) (b d : ℕ)
    (hrank : ∀ u v, G.Adj u v → rank u ≠ rank v)
    (hback : ∀ v, (univ.filter (fun w => G.Adj v w ∧ rank w < rank v)).card ≤ b)
    (hnon : ∀ x, (univ.filter (fun y => y ≠ x ∧ ¬ H.Adj x y)).card ≤ d)
    (hcard : Fintype.card V + b * d ≤ Fintype.card W) :
    G.IsContained H := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact SimpleGraph.IsContained.of_isEmpty
  have : Nonempty V := ⟨v₀⟩
  have hW : 0 < Fintype.card W := by
    have := Fintype.card_pos (α := V); lia
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hW
  -- The partial statement: every finset of vertices can be embedded.
  have key : ∀ S : Finset V, ∃ f : V → W, Set.InjOn f S ∧
      ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → H.Adj (f u) (f w) := by
    intro S
    induction S using Finset.induction_on_max_value rank with
    | empty => exact ⟨fun _ => w₀, by simp, by simp⟩
    | insert a s has hmax ih =>
      obtain ⟨f, hinj, hadj⟩ := ih
      set P := univ.filter (fun w => G.Adj a w ∧ rank w < rank a) with hP
      set B := s.image f ∪ P.biUnion (fun w => univ.filter (fun y => y ≠ f w ∧ ¬ H.Adj (f w) y))
        with hB
      have hs : s.card < Fintype.card V := by
        have : s ⊆ univ.erase a := fun x hx => mem_erase.mpr ⟨by rintro rfl; exact has hx, mem_univ _⟩
        have := card_le_card this
        rw [card_erase_of_mem (mem_univ _), card_univ] at this
        have := Fintype.card_pos (α := V); lia
      have hBcard : B.card < Fintype.card W := by
        calc B.card ≤ (s.image f).card + (P.biUnion _).card := card_union_le _ _
          _ ≤ s.card + P.card * d := by
            gcongr
            · exact card_image_le
            · exact card_biUnion_le_card_mul _ _ _ (fun w _ => hnon (f w))
          _ ≤ s.card + b * d := by gcongr; exact hback a
          _ < Fintype.card W := by lia
      obtain ⟨y, -, hy⟩ : ∃ y ∈ univ, y ∉ B := by
        by_contra! h
        have : univ ⊆ B := fun y hy => h y hy
        have := card_le_card this
        rw [card_univ] at this; lia
      have hyimg : ∀ x ∈ s, f x ≠ y := fun x hx h =>
        hy (mem_union_left _ (mem_image.mpr ⟨x, hx, h⟩))
      have hyadj : ∀ w ∈ s, G.Adj a w → H.Adj (f w) y := by
        intro w hw haw
        have hwr : rank w < rank a :=
          lt_of_le_of_ne (hmax w hw) (hrank a w haw).symm
        have hwP : w ∈ P := by simp [hP, haw, hwr]
        by_contra hn
        exact hy (mem_union_right _ (mem_biUnion.mpr
          ⟨w, hwP, by simp [hn, Ne.symm (hyimg w hw)]⟩))
      have hfa : ∀ x ∈ s, Function.update f a y x = f x := fun x hx =>
        Function.update_of_ne (by rintro rfl; exact has hx) _ _
      refine ⟨Function.update f a y, ?_, ?_⟩
      · intro u hu w hw huw
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hu hw
        rcases hu with hu | hu <;> rcases hw with hw | hw
        · rw [hu, hw]
        · subst hu; rw [Function.update_self, hfa w hw] at huw; exact absurd huw.symm (hyimg w hw)
        · subst hw; rw [Function.update_self, hfa u hu] at huw; exact absurd huw (hyimg u hu)
        · rw [hfa u hu, hfa w hw] at huw; exact hinj hu hw huw
      · intro u hu w hw huw
        rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hw with h2 | h2
        · subst h1 h2; exact absurd huw (G.irrefl)
        · subst h1; rw [Function.update_self, hfa w h2]; exact (hyadj w h2 huw).symm
        · subst h2; rw [Function.update_self, hfa u h1]; exact hyadj u h1 huw.symm
        · rw [hfa u h1, hfa w h2]; exact hadj u h1 w h2 huw
  obtain ⟨f, hinj, hadj⟩ := key univ
  exact ⟨⟨⟨f, fun {u w} h => hadj u (mem_univ _) w (mem_univ _) h⟩,
    fun u w h => hinj (mem_coe.mpr (mem_univ u)) (mem_coe.mpr (mem_univ w)) h⟩⟩
