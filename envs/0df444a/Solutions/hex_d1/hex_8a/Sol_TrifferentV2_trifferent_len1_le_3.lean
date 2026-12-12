-- Prove2me | solution 1 for TrifferentV2.trifferent_len1_le_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:33:28.110771+00:00
-- url     : https://prove2.me/submissions/9a88d672-8c4f-49b9-bf16-bea8e50b2a01

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_7f.hex_c9.Thm_TrifferentV2_allWords_length
import Theorems.hex_48.hex_51.Thm_TrifferentV2_mem_allWords_iff

open TrifferentV2 TrifferentV2.F9

theorem solution (C : List Word) (hC : IsTrifferentCode 1 C) :
    C.length ≤ 3 := by
  have hsub : ∀ x ∈ C, x ∈ allWords 1 := fun x hx => (mem_allWords_iff 1 x).mpr (hC.2.1 x hx)
  have hle : C.length ≤ (allWords 1).length := by
    have hperm : C.length ≤ (allWords 1).length := by
      -- Since C is Nodup and every element of C is in allWords 1, length C <= length (allWords 1)
      have aux : ∀ (l₁ l₂ : List Word), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
        intro l₁
        induction l₁ with
        | nil => intros; simp
        | cons a t ih =>
          intro l₂ hnd hsub'
          rw [List.nodup_cons] at hnd
          have ha_in : a ∈ l₂ := hsub' a (by simp)
          have hsub_t : ∀ x ∈ t, x ∈ l₂.erase a := by
            intro x hx
            have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
            exact (List.mem_erase_of_ne hne).mpr (hsub' x (by simp [hx]))
          have hih := ih (l₂.erase a) hnd.2 hsub_t
          have her : (l₂.erase a).length + 1 = l₂.length := by
            rw [List.length_erase_of_mem ha_in]
            have hpos : l₂.length ≥ 1 := List.length_pos_of_mem ha_in
            omega
          simp only [List.length_cons]
          omega
      exact aux C (allWords 1) hC.1 hsub
    exact hperm
  rw [allWords_length 1] at hle
  simpa using hle
