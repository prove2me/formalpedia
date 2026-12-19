-- Prove2me | solution 1 for LinearSAT.mixed_suffices
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T13:06:38.012816+00:00
-- url     : https://prove2.me/submissions/6c52872b-c14b-4c8b-be18-f838e511e7a1

import Definitions.hex_80.hex_38.Def_LinearSAT_Search

open AtlasA.RAM LinearSAT

private theorem val_mono (v w : Nat → Bool) :
    ∀ (f : BF) (s : Bool),
      (∀ i ∈ namesWithSign f s, v i = true → w i = true) →
      (∀ i ∈ namesWithSign f (!s), v i = false → w i = false) →
      f.val v = s → f.val w = s
  | .var i, s, ht, hf, hval => by
    cases s
    · simp only [BF.val] at hval ⊢
      exact hf i (by simp [namesWithSign]) hval
    · simp only [BF.val] at hval ⊢
      exact ht i (by simp [namesWithSign]) hval
  | .const b, s, _, _, hval => by
    simpa [BF.val] using hval
  | .neg p, s, ht, hf, hval => by
    have ht' : ∀ i ∈ namesWithSign p (!s), v i = true → w i = true := by
      simpa [namesWithSign] using ht
    have hf' : ∀ i ∈ namesWithSign p (!(!s)), v i = false → w i = false := by
      simpa [namesWithSign, Bool.not_not] using hf
    have hp : p.val v = !s := by
      simp only [BF.val] at hval
      cases hv : p.val v <;> cases s <;> simp_all
    have hw : p.val w = !s := val_mono v w p (!s) ht' hf' hp
    simp [BF.val, hw]
  | .both p q, s, ht, hf, hval => by
    have htp : ∀ i ∈ namesWithSign p s, v i = true → w i = true :=
      fun i hi => ht i (Finset.mem_union_left _ hi)
    have htq : ∀ i ∈ namesWithSign q s, v i = true → w i = true :=
      fun i hi => ht i (Finset.mem_union_right _ hi)
    have hfp : ∀ i ∈ namesWithSign p (!s), v i = false → w i = false :=
      fun i hi => hf i (Finset.mem_union_left _ hi)
    have hfq : ∀ i ∈ namesWithSign q (!s), v i = false → w i = false :=
      fun i hi => hf i (Finset.mem_union_right _ hi)
    cases s
    · simp only [BF.val, Bool.and_eq_false_iff] at hval ⊢
      rcases hval with hp | hq
      · exact Or.inl (val_mono v w p false htp hfp hp)
      · exact Or.inr (val_mono v w q false htq hfq hq)
    · simp only [BF.val, Bool.and_eq_true] at hval ⊢
      exact ⟨val_mono v w p true htp hfp hval.1, val_mono v w q true htq hfq hval.2⟩
  | .either p q, s, ht, hf, hval => by
    have htp : ∀ i ∈ namesWithSign p s, v i = true → w i = true :=
      fun i hi => ht i (Finset.mem_union_left _ hi)
    have htq : ∀ i ∈ namesWithSign q s, v i = true → w i = true :=
      fun i hi => ht i (Finset.mem_union_right _ hi)
    have hfp : ∀ i ∈ namesWithSign p (!s), v i = false → w i = false :=
      fun i hi => hf i (Finset.mem_union_left _ hi)
    have hfq : ∀ i ∈ namesWithSign q (!s), v i = false → w i = false :=
      fun i hi => hf i (Finset.mem_union_right _ hi)
    cases s
    · simp only [BF.val, Bool.or_eq_false_iff] at hval ⊢
      exact ⟨val_mono v w p false htp hfp hval.1, val_mono v w q false htq hfq hval.2⟩
    · simp only [BF.val, Bool.or_eq_true] at hval ⊢
      rcases hval with hp | hq
      · exact Or.inl (val_mono v w p true htp hfp hp)
      · exact Or.inr (val_mono v w q true htq hfq hq)

theorem solution (f : BF) :
    Satisfiable f ↔ ∃ v : Nat → Bool, f.val (preferred f v) = true := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, val_mono v (preferred f v) f true ?_ ?_ hv⟩
    · intro i hi hvi
      unfold preferred
      by_cases hm : i ∈ mixed f
      · simp [hm, hvi]
      · simp [hm, hi]
    · intro i hi hvi
      unfold preferred
      by_cases hm : i ∈ mixed f
      · simp [hm, hvi]
      · have hnot : i ∉ namesWithSign f true := by
          intro hpos
          exact hm (Finset.mem_inter.mpr ⟨hpos, hi⟩)
        simp [hm, hnot]
  · rintro ⟨v, hv⟩
    exact ⟨preferred f v, hv⟩
