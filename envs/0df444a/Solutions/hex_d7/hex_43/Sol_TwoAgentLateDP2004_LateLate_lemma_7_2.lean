-- Prove2me | solution 1 for TwoAgentLateDP2004.LateLate.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:49:12.627618+00:00
-- url     : https://prove2.me/submissions/5acef07e-e3f6-40bc-9990-1368ea5a396b

import Mathlib
import Definitions.hex_2b.hex_82.Def_TwoAgentLateDP2004_LateLate_Recurrence

open TwoAgentLateDP2004.LateLate

namespace TwoAgentLateDP2004.LateLate.Aux72

variable {n : ℕ}

lemma prefix_succ {i : ℕ} (hi : i < n) :
    prefixJobs n (i + 1) = insert ⟨i, hi⟩ (prefixJobs n i) := by
  ext j
  simp only [prefixJobs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega

lemma not_mem_prefix {i : ℕ} (hi : i < n) : (⟨i, hi⟩ : Fin n) ∉ prefixJobs n i := by
  simp [prefixJobs]

lemma lt_of_mem_prefix {i : ℕ} {j : Fin n} (hj : j ∈ prefixJobs n i) : j.val < i := by
  simpa [prefixJobs] using hj

/-- Every admissible set bounds the DP value from above. -/
lemma C_le (I : Input n) :
    ∀ i, i ≤ n → ∀ h k (E : Finset (Fin n)), Admissible I i h k E →
      C I i h k ≤ ((selectedCompletion I E : ℝ) : WithTop ℝ) := by
  intro i
  induction i with
  | zero =>
    intro _ h k E _
    simp only [C]
    exact_mod_cast Finset.sum_nonneg (fun j _ => I.p_nonneg j)
  | succ i ih =>
    intro hin h k E hE
    have hi : i < n := by omega
    obtain ⟨hsub, hdl, hA, hB⟩ := hE
    set a : Fin n := ⟨i, hi⟩ with ha
    rw [prefix_succ hi] at hsub hA hB
    simp only [C, dif_pos hi]
    by_cases haE : a ∈ E
    · -- job i is early
      have hsub' : E.erase a ⊆ prefixJobs n i := by
        intro j hj
        have hj' := hsub (Finset.mem_of_mem_erase hj)
        rcases Finset.mem_insert.mp hj' with h1 | h1
        · exact absurd h1 (Finset.ne_of_mem_erase hj)
        · exact h1
      have hdiff : insert a (prefixJobs n i) \ E = prefixJobs n i \ E.erase a := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (h1 ▸ haE) h2
          · exact ⟨h1, fun h3 => h2 h3.2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨Or.inr h1, fun h3 => h2 ⟨?_, h3⟩⟩
          rintro rfl
          exact not_mem_prefix hi h1
      have hadm : Admissible I i h k (E.erase a) := by
        refine ⟨hsub', ?_, by rw [← hdiff]; exact hA, by rw [← hdiff]; exact hB⟩
        intro j hj
        have hjlt : j.val < i := lt_of_mem_prefix (hsub' hj)
        have heq : (E.erase a).filter (fun l => l ≤ j) = E.filter (fun l => l ≤ j) := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, h3⟩
          · rintro ⟨h2, h3⟩
            refine ⟨⟨?_, h2⟩, h3⟩
            rintro rfl
            have : i ≤ j.val := h3
            omega
        rw [heq]
        exact hdl j (Finset.mem_of_mem_erase hj)
      have hIH := ih (by omega) h k _ hadm
      have hsum : selectedCompletion I E = selectedCompletion I (E.erase a) + I.p a := by
        unfold selectedCompletion
        rw [← Finset.sum_erase_add _ _ haE]
      have hfull : E.filter (fun l => l ≤ a) = E := by
        ext l
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hl
        rcases Finset.mem_insert.mp (hsub hl) with h1 | h1
        · exact h1 ▸ le_refl _
        · exact le_of_lt (lt_of_mem_prefix h1)
      have hda : selectedCompletion I E ≤ I.d a := by
        have := hdl a haE
        rw [hfull] at this
        exact this
      have hv : C I i h k + ((I.p a : ℝ) : WithTop ℝ) ≤ ((selectedCompletion I E : ℝ) : WithTop ℝ) := by
        rw [hsum, WithTop.coe_add]
        exact add_le_add hIH le_rfl
      refine min_le_of_left_le ?_
      have hvd : C I i h k + ((I.p a : ℝ) : WithTop ℝ) ≤ ((I.d a : ℝ) : WithTop ℝ) :=
        hv.trans (by exact_mod_cast hda)
      simp only [← ha]
      rw [if_pos hvd]
      exact hv
    · -- job i is omitted
      have hsub' : E ⊆ prefixJobs n i := by
        intro j hj
        rcases Finset.mem_insert.mp (hsub hj) with h1 | h1
        · rw [h1] at hj; exact absurd hj haE
        · exact h1
      have hdiff : insert a (prefixJobs n i) \ E = insert a (prefixJobs n i \ E) := by
        rw [Finset.insert_sdiff_of_notMem _ haE]
      have hnot : a ∉ prefixJobs n i \ E := fun h1 => not_mem_prefix hi (Finset.mem_sdiff.mp h1).1
      rw [hdiff] at hA hB
      refine min_le_of_right_le ?_
      simp only [← ha]
      cases hown : I.owner a
      · rw [Finset.filter_insert, if_neg (by simp [hown])] at hA
        rw [Finset.filter_insert, if_pos hown, Finset.card_insert_of_notMem
          (fun h1 => hnot (Finset.mem_filter.mp h1).1)] at hB
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [if_neg (by omega)]
        exact ih (by omega) h (k - 1) E ⟨hsub', hdl, hA, by omega⟩
      · rw [Finset.filter_insert, if_pos hown, Finset.card_insert_of_notMem
          (fun h1 => hnot (Finset.mem_filter.mp h1).1)] at hA
        rw [Finset.filter_insert, if_neg (by simp [hown])] at hB
        simp only [↓reduceIte]
        rw [if_neg (by omega)]
        exact ih (by omega) (h - 1) k E ⟨hsub', hdl, by omega, hB⟩

/-- A finite DP value is attained by an admissible set. -/
lemma C_attained (I : Input n) :
    ∀ i, i ≤ n → ∀ h k, C I i h k ≠ ⊤ →
      ∃ E, Admissible I i h k E ∧ ((selectedCompletion I E : ℝ) : WithTop ℝ) = C I i h k := by
  intro i
  induction i with
  | zero =>
    intro _ h k _
    refine ⟨∅, ⟨by simp [prefixJobs], by simp, by simp [prefixJobs], by simp [prefixJobs]⟩, ?_⟩
    simp [C, selectedCompletion]
  | succ i ih =>
    intro hin h k hC
    have hi : i < n := by omega
    set a : Fin n := ⟨i, hi⟩ with ha
    simp only [C, dif_pos hi] at hC ⊢
    simp only [← ha] at hC ⊢
    set v := C I i h k + ((I.p a : ℝ) : WithTop ℝ) with hvdef
    set early := (if v ≤ ((I.d a : ℝ) : WithTop ℝ) then v else ⊤) with hearly
    set omitted := (if I.owner a = true then (if h = 0 then ⊤ else C I i (h - 1) k)
      else if k = 0 then ⊤ else C I i h (k - 1)) with homitted
    rcases min_choice early omitted with hm | hm
    · rw [hm] at hC ⊢
      have hvd : v ≤ ((I.d a : ℝ) : WithTop ℝ) := by
        by_contra hc; rw [hearly, if_neg hc] at hC; exact hC rfl
      rw [hearly, if_pos hvd] at hC ⊢
      have hCi : C I i h k ≠ ⊤ := by
        intro h1; rw [hvdef, h1, WithTop.top_add] at hC; exact hC rfl
      obtain ⟨E', ⟨hsub, hdl, hA, hB⟩, hE'⟩ := ih (by omega) h k hCi
      have haE' : a ∉ E' := fun h1 => not_mem_prefix hi (hsub h1)
      have hsum : selectedCompletion I (insert a E') = selectedCompletion I E' + I.p a := by
        unfold selectedCompletion
        rw [Finset.sum_insert haE', add_comm]
      have hvE : ((selectedCompletion I (insert a E') : ℝ) : WithTop ℝ) = v := by
        rw [hsum, WithTop.coe_add, hE']
      have hdiff : insert a (prefixJobs n i) \ insert a E' = prefixJobs n i \ E' := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (Or.inl h1) h2
          · exact ⟨h1, fun h3 => h2 (Or.inr h3)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨Or.inr h1, ?_⟩
          rintro (h3 | h3)
          · rw [h3] at h1; exact not_mem_prefix hi h1
          · exact h2 h3
      refine ⟨insert a E', ⟨?_, ?_, ?_, ?_⟩, hvE⟩
      · rw [prefix_succ hi]; exact Finset.insert_subset_insert _ hsub
      · intro j hj
        rcases Finset.mem_insert.mp hj with h1 | h1
        · subst h1
          have hfull : (insert a E').filter (fun l => l ≤ a) = insert a E' := by
            ext l
            simp only [Finset.mem_filter, and_iff_left_iff_imp, Finset.mem_insert]
            rintro (h2 | h2)
            · exact h2 ▸ le_refl _
            · exact le_of_lt (lt_of_mem_prefix (hsub h2))
          rw [hfull]
          have : ((selectedCompletion I (insert a E') : ℝ) : WithTop ℝ) ≤ ((I.d a : ℝ) : WithTop ℝ) :=
            hvE ▸ hvd
          exact_mod_cast this
        · have hjlt : j.val < i := lt_of_mem_prefix (hsub h1)
          have heq : (insert a E').filter (fun l => l ≤ j) = E'.filter (fun l => l ≤ j) := by
            rw [Finset.filter_insert, if_neg]
            intro h3
            have : i ≤ j.val := h3
            omega
          rw [heq]
          exact hdl j h1
      · rw [prefix_succ hi, hdiff]; exact hA
      · rw [prefix_succ hi, hdiff]; exact hB
    · rw [hm] at hC ⊢
      have hnot : a ∉ prefixJobs n i := not_mem_prefix hi
      have key : ∀ E, E ⊆ prefixJobs n i →
          insert a (prefixJobs n i) \ E = insert a (prefixJobs n i \ E) := by
        intro E hE
        rw [Finset.insert_sdiff_of_notMem _ (fun h1 => hnot (hE h1))]
      have hnot' : ∀ E, a ∉ prefixJobs n i \ E := fun E h1 => hnot (Finset.mem_sdiff.mp h1).1
      rw [homitted] at hC ⊢
      cases hown : I.owner a
      · simp only [hown, Bool.false_eq_true, ↓reduceIte] at hC ⊢
        have hk : k ≠ 0 := by intro h1; rw [if_pos h1] at hC; exact hC rfl
        rw [if_neg hk] at hC ⊢
        obtain ⟨E, ⟨hsub, hdl, hA, hB⟩, hE⟩ := ih (by omega) h (k - 1) hC
        refine ⟨E, ⟨?_, hdl, ?_, ?_⟩, hE⟩
        · rw [prefix_succ hi]; exact hsub.trans (Finset.subset_insert _ _)
        · rw [prefix_succ hi, key E hsub, Finset.filter_insert, if_neg (by simp [hown])]
          exact hA
        · rw [prefix_succ hi, key E hsub, Finset.filter_insert, if_pos hown,
            Finset.card_insert_of_notMem (fun h1 => hnot' E (Finset.mem_filter.mp h1).1)]
          omega
      · simp only [hown, ↓reduceIte] at hC ⊢
        have hh : h ≠ 0 := by intro h1; rw [if_pos h1] at hC; exact hC rfl
        rw [if_neg hh] at hC ⊢
        obtain ⟨E, ⟨hsub, hdl, hA, hB⟩, hE⟩ := ih (by omega) (h - 1) k hC
        refine ⟨E, ⟨?_, hdl, ?_, ?_⟩, hE⟩
        · rw [prefix_succ hi]; exact hsub.trans (Finset.subset_insert _ _)
        · rw [prefix_succ hi, key E hsub, Finset.filter_insert, if_pos hown,
            Finset.card_insert_of_notMem (fun h1 => hnot' E (Finset.mem_filter.mp h1).1)]
          omega
        · rw [prefix_succ hi, key E hsub, Finset.filter_insert, if_neg (by simp [hown])]
          exact hB

end TwoAgentLateDP2004.LateLate.Aux72

open TwoAgentLateDP2004.LateLate.Aux72 in
theorem solution {n : ℕ} (I : TwoAgentLateDP2004.LateLate.Input n) (_hEDD : Monotone I.d)
    (i h k : ℕ) (hi : i ≤ n) :
    (∀ c : ℝ, TwoAgentLateDP2004.LateLate.C I i h k = (c : WithTop ℝ) →
      (∃ E, TwoAgentLateDP2004.LateLate.Admissible I i h k E ∧
        TwoAgentLateDP2004.LateLate.selectedCompletion I E = c) ∧
      ∀ E, TwoAgentLateDP2004.LateLate.Admissible I i h k E →
        c ≤ TwoAgentLateDP2004.LateLate.selectedCompletion I E) ∧
    (TwoAgentLateDP2004.LateLate.C I i h k = ⊤ →
      ¬ ∃ E, TwoAgentLateDP2004.LateLate.Admissible I i h k E) := by
  refine ⟨fun c hc => ⟨?_, fun E hE => ?_⟩, fun hC ⟨E, hE⟩ => ?_⟩
  · obtain ⟨E, hE, hsum⟩ := C_attained I i hi h k (by rw [hc]; exact WithTop.coe_ne_top)
    exact ⟨E, hE, by rw [hc] at hsum; exact_mod_cast hsum⟩
  · have := C_le I i hi h k E hE
    rw [hc] at this
    exact_mod_cast this
  · have := C_le I i hi h k E hE
    rw [hC] at this
    exact WithTop.coe_ne_top (top_le_iff.mp this)
