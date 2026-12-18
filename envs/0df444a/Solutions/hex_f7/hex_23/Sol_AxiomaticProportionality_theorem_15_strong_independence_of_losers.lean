-- Prove2me | solution 1 for AxiomaticProportionality.theorem_15_strong_independence_of_losers
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:59:30.501943+00:00
-- url     : https://prove2.me/submissions/12269449-fb9b-442b-9f5d-1ca83daf79cb

import Mathlib
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms

open AxiomaticProportionality

namespace AP_S

theorem rr (I : Instance) (X Y : Finset ℕ) (h : I.k ≤ X.card) (h' : I.k ≤ Y.card)
    (hY : Y ⊆ X) : (I.restrict X h).restrict Y h' = I.restrict Y h' := by
  cases I
  simp only [Instance.restrict]
  congr 1
  funext i
  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hY]

theorem rself (I : Instance) (h : I.k ≤ I.C.card) : I.restrict I.C h = I := by
  cases I with
  | mk n n_pos C A A_subset k k_pos k_le_card =>
    simp only [Instance.restrict]
    congr 1
    funext i
    exact Finset.inter_eq_left.mpr (A_subset i)

theorem mem_of_eq (f : ProportionalityNotion) (I : Instance) (X Y : Finset ℕ)
    (h : I.k ≤ X.card) (h' : I.k ≤ Y.card) (hXY : X = Y) (W : Finset ℕ)
    (hW : W ∈ f (I.restrict X h)) : W ∈ f (I.restrict Y h') := by
  subst hXY; exact hW

/-- iterated independence of losers -/
theorem iterIL (f : ProportionalityNotion) (hIL : IndependenceOfLosers f) (I : Instance)
    (W : Finset ℕ) (hW : W ∈ f I) :
    ∀ T : Finset ℕ, T ⊆ I.C \ W → ∀ h : I.k ≤ (I.C \ T).card, W ∈ f (I.restrict (I.C \ T) h) := by
  have hcom := f.sel_committee I W hW
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ h
    have : I.C \ ∅ = I.C := by simp
    have h2 := mem_of_eq f I I.C (I.C \ ∅) I.k_le_card h this.symm W (by rw [rself]; exact hW)
    exact h2
  | insert c T hcT ih =>
    intro hsub h
    have hT : T ⊆ I.C \ W := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    have hc : c ∈ I.C \ W := hsub (Finset.mem_insert_self c T)
    have hWsub : ∀ T' : Finset ℕ, T' ⊆ I.C \ W → W ⊆ I.C \ T' := by
      intro T' hT' x hx
      rw [Finset.mem_sdiff]
      refine ⟨hcom.1 hx, fun hxT => ?_⟩
      exact (Finset.mem_sdiff.mp (hT' hxT)).2 hx
    have hk : I.k ≤ (I.C \ T).card := by
      rw [← hcom.2]; exact Finset.card_le_card (hWsub T hT)
    have h1 := ih hT hk
    have hc' : c ∈ (I.restrict (I.C \ T) hk).C \ W := by
      show c ∈ (I.C \ T) \ W
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      exact ⟨⟨(Finset.mem_sdiff.mp hc).1, hcT⟩, (Finset.mem_sdiff.mp hc).2⟩
    have heq : (I.C \ T).erase c = I.C \ insert c T := by
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
    have hk2 : I.k ≤ ((I.C \ T).erase c).card := by rw [heq]; exact h
    have h2 : W ∈ f ((I.restrict (I.C \ T) hk).restrict ((I.C \ T).erase c) hk2) :=
      hIL _ W h1 c hc' hk2
    rw [rr I (I.C \ T) ((I.C \ T).erase c) hk hk2 (Finset.erase_subset _ _)] at h2
    exact mem_of_eq f I _ _ hk2 h heq W h2

theorem restrictIL (f : ProportionalityNotion) (hIL : IndependenceOfLosers f) (I : Instance)
    (W : Finset ℕ) (hW : W ∈ f I) (C' : Finset ℕ) (h1 : W ⊆ C') (h2 : C' ⊆ I.C)
    (h : I.k ≤ C'.card) : W ∈ f (I.restrict C' h) := by
  have hT : I.C \ C' ⊆ I.C \ W := Finset.sdiff_subset_sdiff (le_refl _) h1
  have heq : I.C \ (I.C \ C') = C' := Finset.sdiff_sdiff_eq_self h2
  have hk : I.k ≤ (I.C \ (I.C \ C')).card := by rw [heq]; exact h
  exact mem_of_eq f I _ _ hk h heq W (iterIL f hIL I W hW _ hT hk)

theorem unionStep (f : ProportionalityNotion) (hS : StrongIndependenceOfLosers f) (I : Instance)
    (W : Finset ℕ) (hcom : I.IsCommittee W) (h0 : ∀ h : I.k ≤ W.card, W ∈ f (I.restrict W h))
    (hc : ∀ c ∈ I.C \ W, ∀ h : I.k ≤ (insert c W).card, W ∈ f (I.restrict (insert c W) h)) :
    ∀ T : Finset ℕ, T ⊆ I.C \ W → ∀ h : I.k ≤ (W ∪ T).card, W ∈ f (I.restrict (W ∪ T) h) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ h
    have hk : I.k ≤ W.card := hcom.2.ge
    exact mem_of_eq f I W (W ∪ ∅) hk h (by simp) W (h0 hk)
  | insert c T _ ih =>
    intro hsub h
    have hT : T ⊆ I.C \ W := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    have hcm : c ∈ I.C \ W := hsub (Finset.mem_insert_self c T)
    have hk1 : I.k ≤ (W ∪ T).card := le_trans hcom.2.ge (Finset.card_le_card Finset.subset_union_left)
    have hk2 : I.k ≤ (insert c W).card := le_trans hcom.2.ge (Finset.card_le_card (Finset.subset_insert _ _))
    have hsubC : ∀ T' : Finset ℕ, T' ⊆ I.C \ W → W ∪ T' ⊆ I.C := by
      intro T' hT' x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hcom.1 hx
      · exact (Finset.mem_sdiff.mp (hT' hx)).1
    have hcC : insert c W ⊆ I.C := Finset.insert_subset (Finset.mem_sdiff.mp hcm).1 hcom.1
    have heq : W ∪ T ∪ insert c W = W ∪ insert c T := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hk3 : I.k ≤ (W ∪ T ∪ insert c W).card := by rw [heq]; exact h
    have := hS.2 I W (W ∪ T) (insert c W) (hsubC T hT) hcC hk1 hk2 hk3 (ih hT hk1) (hc c hcm hk2)
    exact mem_of_eq f I _ _ hk3 h heq W this

theorem sil_to_scc (f : ProportionalityNotion) (hS : StrongIndependenceOfLosers f) :
    SingleCandidateCondition f := by
  intro I W hcom
  constructor
  · intro hW
    refine ⟨fun h => restrictIL f hS.1 I W hW W (le_refl _) hcom.1 h, ?_⟩
    intro c hc h
    exact restrictIL f hS.1 I W hW (insert c W) (Finset.subset_insert _ _)
      (Finset.insert_subset (Finset.mem_sdiff.mp hc).1 hcom.1) h
  · rintro ⟨h0, hc⟩
    have heq : W ∪ (I.C \ W) = I.C := Finset.union_sdiff_of_subset hcom.1
    have hk : I.k ≤ (W ∪ (I.C \ W)).card := by rw [heq]; exact I.k_le_card
    have := unionStep f hS I W hcom h0 hc (I.C \ W) (le_refl _) hk
    have h2 := mem_of_eq f I _ _ hk I.k_le_card heq W this
    rwa [rself] at h2

theorem scc_to_sil (f : ProportionalityNotion) (hC : SingleCandidateCondition f) :
    StrongIndependenceOfLosers f := by
  constructor
  · intro I W hW c0 hc0 h
    have hcom := f.sel_committee I W hW
    have hWsub : W ⊆ I.C.erase c0 := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxc => (Finset.mem_sdiff.mp hc0).2 (hxc ▸ hx), hcom.1 hx⟩
    have hcomJ : (I.restrict (I.C.erase c0) h).IsCommittee W := ⟨hWsub, hcom.2⟩
    have hI := (hC I W hcom).mp hW
    refine (hC _ W hcomJ).mpr ⟨?_, ?_⟩
    · intro h'
      rw [rr I _ W h h' hWsub]
      exact hI.1 h'
    · intro c hc h'
      have hcJ : c ∈ I.C.erase c0 := (Finset.mem_sdiff.mp hc).1
      have hsub : insert c W ⊆ I.C.erase c0 := Finset.insert_subset hcJ hWsub
      rw [rr I _ _ h h' hsub]
      exact hI.2 c (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hcJ, (Finset.mem_sdiff.mp hc).2⟩) h'
  · intro I W C' C'' hC' hC'' h' h'' h hW' hW''
    have hcom' := f.sel_committee _ W hW'
    have hcom'' := f.sel_committee _ W hW''
    have hWs' : W ⊆ C' := hcom'.1
    have hWs'' : W ⊆ C'' := hcom''.1
    have hWu : W ⊆ C' ∪ C'' := hWs'.trans Finset.subset_union_left
    have hcomK : (I.restrict (C' ∪ C'') h).IsCommittee W := ⟨hWu, hcom'.2⟩
    have hA := (hC _ W hcom').mp hW'
    have hB := (hC _ W hcom'').mp hW''
    refine (hC _ W hcomK).mpr ⟨?_, ?_⟩
    · intro hk
      rw [rr I _ W h hk hWu]
      have := hA.1 hk
      rwa [rr I _ W h' hk hWs'] at this
    · intro c hc hk
      have hcu := (Finset.mem_sdiff.mp hc).1
      have hcW := (Finset.mem_sdiff.mp hc).2
      have hsubu : insert c W ⊆ C' ∪ C'' := Finset.insert_subset hcu hWu
      rw [rr I _ _ h hk hsubu]
      rcases Finset.mem_union.mp hcu with hc1 | hc1
      · have := hA.2 c (Finset.mem_sdiff.mpr ⟨hc1, hcW⟩) hk
        rwa [rr I _ _ h' hk (Finset.insert_subset hc1 hWs')] at this
      · have := hB.2 c (Finset.mem_sdiff.mpr ⟨hc1, hcW⟩) hk
        rwa [rr I _ _ h'' hk (Finset.insert_subset hc1 hWs'')] at this

theorem printed_to_sil (f : ProportionalityNotion) (hP : PrintedSingleCandidateCondition f) :
    StrongIndependenceOfLosers f := by
  constructor
  · intro I W hW c0 hc0 h
    have hcom := f.sel_committee I W hW
    have hWsub : W ⊆ I.C.erase c0 := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxc => (Finset.mem_sdiff.mp hc0).2 (hxc ▸ hx), hcom.1 hx⟩
    have hcomJ : (I.restrict (I.C.erase c0) h).IsCommittee W := ⟨hWsub, hcom.2⟩
    have hI := (hP I W hcom).mp hW
    refine (hP _ W hcomJ).mpr ?_
    intro c hc h'
    have hcJ : c ∈ I.C.erase c0 := (Finset.mem_sdiff.mp hc).1
    have hsub : insert c W ⊆ I.C.erase c0 := Finset.insert_subset hcJ hWsub
    rw [rr I _ _ h h' hsub]
    exact hI c (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hcJ, (Finset.mem_sdiff.mp hc).2⟩) h'
  · intro I W C' C'' hC' hC'' h' h'' h hW' hW''
    have hcom' := f.sel_committee _ W hW'
    have hcom'' := f.sel_committee _ W hW''
    have hWs' : W ⊆ C' := hcom'.1
    have hWs'' : W ⊆ C'' := hcom''.1
    have hWu : W ⊆ C' ∪ C'' := hWs'.trans Finset.subset_union_left
    have hcomK : (I.restrict (C' ∪ C'') h).IsCommittee W := ⟨hWu, hcom'.2⟩
    have hA := (hP _ W hcom').mp hW'
    have hB := (hP _ W hcom'').mp hW''
    refine (hP _ W hcomK).mpr ?_
    intro c hc hk
    have hcu := (Finset.mem_sdiff.mp hc).1
    have hcW := (Finset.mem_sdiff.mp hc).2
    have hsubu : insert c W ⊆ C' ∪ C'' := Finset.insert_subset hcu hWu
    rw [rr I _ _ h hk hsubu]
    rcases Finset.mem_union.mp hcu with hc1 | hc1
    · have := hA c (Finset.mem_sdiff.mpr ⟨hc1, hcW⟩) hk
      rwa [rr I _ _ h' hk (Finset.insert_subset hc1 hWs')] at this
    · have := hB c (Finset.mem_sdiff.mpr ⟨hc1, hcW⟩) hk
      rwa [rr I _ _ h'' hk (Finset.insert_subset hc1 hWs'')] at this

end AP_S

theorem solution (f : ProportionalityNotion) :
    (StrongIndependenceOfLosers f ↔ SingleCandidateCondition f) ∧
      (PrintedSingleCandidateCondition f → StrongIndependenceOfLosers f) :=
  ⟨⟨AP_S.sil_to_scc f, AP_S.scc_to_sil f⟩, AP_S.printed_to_sil f⟩
