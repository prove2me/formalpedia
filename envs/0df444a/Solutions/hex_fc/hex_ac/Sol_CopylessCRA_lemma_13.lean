-- Prove2me | solution 1 for CopylessCRA.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T02:50:12.311165+00:00
-- url     : https://prove2.me/submissions/2202a09f-03f3-43ad-840a-b9fc216a86d4

import Definitions.hex_28.hex_67.Def_CopylessCRA_returnWords

open CopylessCRA

private theorem delta_append {S α : Type*} (δ : S → α → S) (s : S) (u v : List α) :
    deltaWord δ s (u ++ v) = deltaWord δ (deltaWord δ s u) v := by
  simp [deltaWord, List.foldl_append]

private theorem mem_image_word {S α : Type*} [Fintype S] [DecidableEq S]
    {δ : S → α → S} {w : List α} {x : S} :
    x ∈ imageWord δ w ↔ ∃ s, deltaWord δ s w = x := by
  simp [imageWord]

private theorem image_suffix {S α : Type*} [Fintype S] [DecidableEq S]
    (δ : S → α → S) (u v : List α) : imageWord δ (u ++ v) ⊆ imageWord δ v := by
  intro x hx
  obtain ⟨s, rfl⟩ := mem_image_word.mp hx
  exact mem_image_word.mpr ⟨deltaWord δ s u, (delta_append δ s u v).symm⟩

private theorem bij_on_of_surjective {S : Type*} [DecidableEq S] (U : Finset S) (f : S → S)
    (hm : Set.MapsTo f (U : Set S) (U : Set S))
    (hs : Set.SurjOn f (U : Set S) (U : Set S)) :
    Set.BijOn f (U : Set S) (U : Set S) := by
  let g : ↥U → ↥U := fun a => ⟨f a, hm a.2⟩
  have hgs : Function.Surjective g := by
    intro b
    obtain ⟨a, ha, hab⟩ := hs b.2
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  refine ⟨hm, ?_, hs⟩
  intro a ha b hb h
  exact congrArg Subtype.val ((Finite.injective_iff_surjective.mpr hgs)
    (show g ⟨a, ha⟩ = g ⟨b, hb⟩ from Subtype.ext h))

private theorem repeat_fixes {S α : Type*} [DecidableEq S] (δ : S → α → S)
    (U : Finset S) (w : List α)
    (hw : Set.BijOn (fun s => deltaWord δ s w) (U : Set S) (U : Set S))
    (s : S) (hs : s ∈ U) :
    deltaWord δ s (List.replicate U.card.factorial w).flatten = s := by
  classical
  let p : Equiv.Perm ↥U := hw.equiv _
  have hp : p ^ U.card.factorial = 1 := by
    simpa only [Fintype.card_perm, Fintype.card_coe] using pow_card_eq_one (x := p)
  have hiter (n : ℕ) (a : ↥U) :
      deltaWord δ (a : S) (List.replicate n w).flatten = ((p ^ n) a : S) := by
    induction n generalizing a with
    | zero => simp [deltaWord]
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, delta_append, pow_succ, Equiv.Perm.mul_apply]
      exact ih (p a)
  rw [hiter U.card.factorial ⟨s, hs⟩, hp]
  rfl

theorem solution {S α : Type*} [Fintype S] [DecidableEq S] (δ : S → α → S) (t : List α)
    (ht : IsMinImageWord δ t) :
    Set.BijOn (fun s => deltaWord δ s t) (imageWord δ t : Set S) (imageWord δ t : Set S) ∧
    imageWord δ (eWord δ t) = imageWord δ t ∧
    (∀ s ∈ imageWord δ t, deltaWord δ s (eWord δ t) = s) ∧
    ∀ x : List α,
      Set.BijOn (fun s => deltaWord δ s (eWord δ t ++ x ++ eWord δ t))
        (imageWord δ t : Set S) (imageWord δ t : Set S) ∧
      ∀ s ∈ imageWord δ t, deltaWord δ s
        (List.replicate (imageWord δ t).card.factorial (eWord δ t ++ x ++ eWord δ t)).flatten = s := by
  let U := imageWord δ t
  have htt : imageWord δ (t ++ t) = U :=
    Finset.eq_of_subset_of_card_le (image_suffix δ t t) (ht _)
  have htperm : Set.BijOn (fun s => deltaWord δ s t) (U : Set S) (U : Set S) := by
    apply bij_on_of_surjective
    · intro a _
      exact mem_image_word.mpr ⟨a, rfl⟩
    · intro b hb
      have hb' : b ∈ imageWord δ (t ++ t) := htt.symm ▸ hb
      obtain ⟨a, ha⟩ := mem_image_word.mp hb'
      exact ⟨deltaWord δ a t, mem_image_word.mpr ⟨a, rfl⟩,
        (delta_append δ a t t).symm.trans ha⟩
  let e := eWord δ t
  have hsub (a : S) (n : ℕ) :
      deltaWord δ a (List.replicate (n + 1) t).flatten ∈ U := by
    induction n generalizing a with
    | zero => simp only [Nat.zero_add, List.replicate_one, List.flatten_cons, List.flatten_nil,
        List.append_nil]
              exact mem_image_word.mpr ⟨a, rfl⟩
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, delta_append]
      exact ih (deltaWord δ a t)
  have he : imageWord δ e = U := by
    apply Finset.eq_of_subset_of_card_le _ (ht e)
    intro x hx
    obtain ⟨a, rfl⟩ := mem_image_word.mp hx
    have h := Nat.succ_pred_eq_of_pos (Nat.factorial_pos U.card)
    change deltaWord δ a (List.replicate U.card.factorial t).flatten ∈ U
    rw [← h]
    exact hsub a (U.card.factorial - 1)
  have hfix (s : S) (hs : s ∈ U) : deltaWord δ s e = s :=
    repeat_fixes δ U t htperm s hs
  refine ⟨htperm, he, hfix, fun x => ?_⟩
  let w := e ++ x ++ e
  have hw : imageWord δ w = U := by
    apply Finset.eq_of_subset_of_card_le _ (ht w)
    change imageWord δ w ⊆ U
    rw [← he]
    exact image_suffix δ (e ++ x) e
  have hwperm : Set.BijOn (fun s => deltaWord δ s w) (U : Set S) (U : Set S) := by
    apply bij_on_of_surjective
    · intro a _
      rw [← hw]
      exact mem_image_word.mpr ⟨a, rfl⟩
    · intro b hb
      have hb' : b ∈ imageWord δ w := hw.symm ▸ hb
      obtain ⟨a, ha⟩ := mem_image_word.mp hb'
      have haU : deltaWord δ a e ∈ U := he ▸ mem_image_word.mpr ⟨a, rfl⟩
      refine ⟨deltaWord δ a e, haU, ?_⟩
      change deltaWord δ (deltaWord δ a e) (e ++ x ++ e) = b
      rw [List.append_assoc, delta_append, hfix _ haU]
      simpa only [w, List.append_assoc, delta_append] using ha
  exact ⟨hwperm, repeat_fixes δ U w hwperm⟩
