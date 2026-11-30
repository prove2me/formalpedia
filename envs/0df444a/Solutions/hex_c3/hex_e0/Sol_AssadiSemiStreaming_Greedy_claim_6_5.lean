-- Prove2me | solution 1 for AssadiSemiStreaming.Greedy.claim_6_5
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T21:09:45.68581+00:00
-- url     : https://prove2.me/submissions/3a651df6-e24d-49b0-8ff9-728a2448073f

import Definitions.hex_d7.hex_a2.Def_AssadiSemiStreaming_Greedy_Construction

open AssadiSemiStreaming.Greedy

lemma zip_uniq {α β : Type} (l1 : List α) (l2 : List β) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (e f : α × β) (he : e ∈ l1.zip l2) (hf : f ∈ l1.zip l2) (h : e.1 = f.1 ∨ e.2 = f.2) : e = f := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hf
  have hi1 : i < l1.length := by simp [List.length_zip] at hi; omega
  have hi2 : i < l2.length := by simp [List.length_zip] at hi; omega
  have hi1' : i' < l1.length := by simp [List.length_zip] at hi'; omega
  have hi2' : i' < l2.length := by simp [List.length_zip] at hi'; omega
  have : i = i' := by
    rcases h with h | h
    · simp only [List.getElem_zip] at h
      exact (h1.getElem_inj_iff).mp h
    · simp only [List.getElem_zip] at h
      exact (h2.getElem_inj_iff).mp h
  subst this; rfl

lemma mem_cp {m : ℕ} (e : WalkLabel m × WalkLabel m) (he : e ∈ constructedPairs m) :
    ∃ j t, j ∈ Finset.Icc 1 (2 * m - 1) ∧ e ∈ bucketPairs m j t := by
  classical
  unfold constructedPairs at he
  simp only [Finset.mem_biUnion] at he
  obtain ⟨j, hj, t, _, h⟩ := he
  exact ⟨j, t, hj, by convert h⟩

lemma mem_bp {m j t : ℕ} (e : WalkLabel m × WalkLabel m) (he : e ∈ bucketPairs m j t) :
    e ∈ (bucket m false j t).toList.zip (bucket m true (2 * m - j) t).toList := by
  classical
  unfold bucketPairs at he
  have := List.mem_toFinset.mp (by convert he)
  convert this

lemma bucket_inv {m j t : ℕ} {b : Bool} (x : WalkLabel m) (hx : x ∈ bucket m b j t) :
    walkMaximum m b x = j ∧ maximumTime m b x = t := by
  classical
  unfold bucket at hx
  have := (Finset.mem_filter.mp (by convert hx)).2
  exact ⟨this.2.1, this.2.2⟩

theorem solution (m : ℕ) (hm : 1 ≤ m) :
    (constructedBlueprint m).Matching := by
  classical
  intro e he f hf hef
  have toCP : ∀ e ∈ (constructedBlueprint m).edges, e ∈ constructedPairs m := by
    intro e he
    unfold Blueprint.edges at he
    have h := (Finset.mem_filter.mp (by convert he)).2
    unfold constructedBlueprint at h
    simp only at h
    split_ifs at h with h1
    · exact h1
    all_goals simp at h
  obtain ⟨j, t, hj, hej⟩ := mem_cp e (toCP e he)
  obtain ⟨j', t', hj', hfj⟩ := mem_cp f (toCP f hf)
  have ez := mem_bp e hej
  have fz := mem_bp f hfj
  have e1 := List.of_mem_zip ez
  have f1 := List.of_mem_zip fz
  rw [Finset.mem_toList, Finset.mem_toList] at e1 f1
  have hsame : j = j' ∧ t = t' := by
    rcases hef with h | h
    · have a := bucket_inv _ e1.1
      have b := bucket_inv _ f1.1
      rw [h] at a
      exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩
    · have a := bucket_inv _ e1.2
      have b := bucket_inv _ f1.2
      rw [h] at a
      have := a.1.symm.trans b.1
      simp only [Finset.mem_Icc] at hj hj'
      exact ⟨by omega, a.2.symm.trans b.2⟩
  obtain ⟨rfl, rfl⟩ := hsame
  exact zip_uniq _ _ (Finset.nodup_toList _) (Finset.nodup_toList _) e f ez fz hef
