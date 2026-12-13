-- Prove2me | solution 1 for MindUploadOpen.FlexibleAntichain.canonical_minors_antichain_question
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:04:30.449474+00:00
-- url     : https://prove2.me/submissions/e30e434f-5a27-4c3c-9b15-4abe4499a8e8

import Definitions.hex_ed.hex_88.Def_MOP_FlexibleAntichain

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.MinimalSimplicial
open MindUploadOpen.FlexibleAntichain

lemma P07_pair_card {α : Type*} [DecidableEq α] {A B X : Finset α} (hA : A ⊆ X) (hB : B ⊆ X)
    (hX : X.card ≤ 2) (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) : A.card = 1 := by
  have hAne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with h | h
    · exact absurd (h ▸ Finset.empty_subset B) hAB
    · exact h
  have h1 : 1 ≤ A.card := Finset.card_pos.mpr hAne
  by_contra hne
  have h2 : X.card ≤ A.card := by
    have := Finset.card_le_card hA
    omega
  have h3 := Finset.eq_of_subset_of_card_le hA h2
  exact hBA (by rw [h3]; exact hB)

lemma P07_no_triple {α : Type*} [DecidableEq α] {A B C X : Finset α} (hA : A ⊆ X) (hB : B ⊆ X)
    (hC : C ⊆ X) (hX : X.card ≤ 2)
    (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) (hAC : ¬ A ⊆ C) (hCA : ¬ C ⊆ A)
    (hBC : ¬ B ⊆ C) (hCB : ¬ C ⊆ B) : False := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (P07_pair_card hA hB hX hAB hBA)
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (P07_pair_card hB hA hX hBA hAB)
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (P07_pair_card hC hA hX hCA hAC)
  have hab : a ≠ b := by rintro rfl; exact hAB (Finset.Subset.refl _)
  have hac : a ≠ c := by rintro rfl; exact hAC (Finset.Subset.refl _)
  have hbc : b ≠ c := by rintro rfl; exact hBC (Finset.Subset.refl _)
  have h3 : ({a, b, c} : Finset α).card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hsub : ({a, b, c} : Finset α) ⊆ X := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hA (Finset.mem_singleton_self _)
    · exact hB (Finset.mem_singleton_self _)
    · exact hC (Finset.mem_singleton_self _)
  have := Finset.card_le_card hsub
  omega

theorem solution
    (m k : ℕ) (hm : 2 ≤ m) (C D : Code m)
    (hCzero : ∅ ∈ C) (hDzero : ∅ ∈ D)
    (hCclosed : IntersectionComplete C) (hDclosed : IntersectionComplete D)
    (hCsingle : ∀ i : Fin m, {i} ∈ C)
    (hDsingle : ∀ i : Fin m, {i} ∈ D)
    (hCweight : MaxWeight C k) (hDweight : MaxWeight D k)
    (hminor : IsMinor (singletonSunflower C) (singletonSunflower D)) :
    CodeIsomorphic (singletonSunflower C) (singletonSunflower D) := by
  classical
  obtain ⟨f, hf, hsurj⟩ := hminor
  have hemptyC : (∅ : Finset (Fin (m+1))) ∈ singletonSunflower C := Or.inl ⟨∅, hCzero, by simp⟩
  have hsingC : ∀ j : Fin (m+1), ({j} : Finset (Fin (m+1))) ∈ singletonSunflower C := by
    intro j
    induction j using Fin.lastCases with
    | last => exact Or.inr (Or.inr (Or.inl rfl))
    | cast i => exact Or.inl ⟨{i}, hCsingle i, by simp⟩
  have hpairC : ∀ i : Fin m, ({i.castSucc, Fin.last m} : Finset (Fin (m+1))) ∈ singletonSunflower C :=
    fun i => Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
  have huC : ((Finset.univ : Finset (Fin m)).map Fin.castSuccEmb) ∈ singletonSunflower C :=
    Or.inr (Or.inl rfl)
  have huD : ((Finset.univ : Finset (Fin m)).map Fin.castSuccEmb) ∈ singletonSunflower D :=
    Or.inr (Or.inl rfl)
  have hnotuniv : (Finset.univ : Finset (Fin (m+1))) ∉ singletonSunflower C := by
    rintro (⟨c, -, hc⟩ | hc | hc | ⟨i, hc⟩)
    · have : Fin.last m ∈ c.map Fin.castSuccEmb := by rw [← hc]; exact Finset.mem_univ _
      obtain ⟨a, -, ha⟩ := Finset.mem_map.mp this
      exact Fin.castSucc_ne_last a (by simpa using ha)
    · have : Fin.last m ∈ (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb := by
        rw [← hc]; exact Finset.mem_univ _
      obtain ⟨a, -, ha⟩ := Finset.mem_map.mp this
      exact Fin.castSucc_ne_last a (by simpa using ha)
    · have h1 := congrArg Finset.card hc
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h1
      omega
    · have h1 := congrArg Finset.card hc
      have h2 := Finset.card_insert_le (i.castSucc) ({Fin.last m} : Finset (Fin (m+1)))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      rw [Finset.card_singleton] at h2
      omega
  have hDlast : ∀ d ∈ singletonSunflower D, Fin.last m ∈ d → d.card ≤ 2 := by
    rintro d (⟨c, -, rfl⟩ | rfl | rfl | ⟨i, rfl⟩) h
    · exfalso
      obtain ⟨a, -, ha⟩ := Finset.mem_map.mp h
      exact Fin.castSucc_ne_last a (by simpa using ha)
    · exfalso
      obtain ⟨a, -, ha⟩ := Finset.mem_map.mp h
      exact Fin.castSucc_ne_last a (by simpa using ha)
    · simp
    · exact (Finset.card_insert_le _ _).trans (by simp)
  have hDsub : ∀ d : Finset (Fin (m+1)), Fin.last m ∉ d →
      d ⊆ (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb := by
    intro d hd x hx
    have hxne : x ≠ Fin.last m := fun h => hd (h ▸ hx)
    obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hxne
    exact Finset.mem_map_of_mem _ (Finset.mem_univ y)
  have hDm2 : m = 2 → ∀ d ∈ singletonSunflower D, d.card ≤ 2 := by
    intro hm2 d hd
    by_cases h : Fin.last m ∈ d
    · exact hDlast d hd h
    · have := Finset.card_le_card (hDsub d h)
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
      omega
  have hσ : ∀ j : Fin (m+1), ∃ σ : Finset (Fin (m+1)),
      ∀ d : ↥(singletonSunflower D), j ∈ (f d).val ↔ σ ⊆ d.val := by
    intro j
    have hPT : ProperTrunk (singletonSunflower C) (Trunk (singletonSunflower C) {j}) := by
      refine ⟨Or.inr ⟨{j}, rfl⟩, ?_⟩
      intro h
      have : (⟨∅, hemptyC⟩ : ↥(singletonSunflower C)) ∈ Trunk (singletonSunflower C) {j} :=
        h ▸ Set.mem_univ _
      simp [Trunk] at this
    obtain ⟨h1 | ⟨σ, hσ⟩, -⟩ := hf _ hPT
    · exfalso
      obtain ⟨d, hd⟩ := hsurj ⟨{j}, hsingC j⟩
      have h2 : (f d).val = {j} := by rw [hd]
      have : d ∈ f ⁻¹' Trunk (singletonSunflower C) {j} := by
        show {j} ⊆ (f d).val
        simp [h2]
      rw [h1] at this
      exact this
    · refine ⟨σ, fun d => ?_⟩
      have : d ∈ f ⁻¹' Trunk (singletonSunflower C) {j} ↔ d ∈ Trunk (singletonSunflower D) σ := by
        rw [hσ]
      simpa [Trunk] using this
  choose σ hσ using hσ
  have hreal : ∀ c ∈ singletonSunflower C, ∃ d ∈ singletonSunflower D,
      ∀ j, j ∈ c ↔ σ j ⊆ d := by
    intro c hc
    obtain ⟨d, hd⟩ := hsurj ⟨c, hc⟩
    refine ⟨d.val, d.property, fun j => ?_⟩
    rw [← hσ j d, hd]
  have hanti : ∀ i j, i ≠ j → ¬ σ i ⊆ σ j := by
    intro i j hij hsub
    obtain ⟨d, -, hd⟩ := hreal {j} (hsingC j)
    have hj : σ j ⊆ d := (hd j).mp (Finset.mem_singleton_self j)
    have hi : ¬ σ i ⊆ d := fun h => hij (Finset.mem_singleton.mp ((hd i).mpr h))
    exact hi (hsub.trans hj)
  have hcard2 : ∀ i : Fin m, ∃ d : Finset (Fin (m+1)),
      σ i.castSucc ⊆ d ∧ σ (Fin.last m) ⊆ d ∧ d.card ≤ 2 := by
    intro i
    obtain ⟨d, hdD, hd⟩ := hreal _ (hpairC i)
    have h1 : σ i.castSucc ⊆ d := (hd _).mp (by simp)
    have h2 : σ (Fin.last m) ⊆ d := (hd _).mp (by simp)
    refine ⟨d, h1, h2, ?_⟩
    by_cases hLd : Fin.last m ∈ d
    · exact hDlast d hdD hLd
    by_cases hm2 : m = 2
    · exact hDm2 hm2 d hdD
    exfalso
    have hm3 : 3 ≤ m := by omega
    have hσL : σ (Fin.last m) ⊆ (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb :=
      h2.trans (hDsub d hLd)
    obtain ⟨e, heD, he⟩ := hreal _ huC
    have hi' : ∀ k : Fin m, σ k.castSucc ⊆ e :=
      fun k => (he _).mp (Finset.mem_map_of_mem _ (Finset.mem_univ k))
    by_cases hLe' : Fin.last m ∈ e
    · have hec := hDlast e heD hLe'
      have n01 : (⟨0, by omega⟩ : Fin m).castSucc ≠ (⟨1, by omega⟩ : Fin m).castSucc := by
        simp [Fin.ext_iff]
      have n02 : (⟨0, by omega⟩ : Fin m).castSucc ≠ (⟨2, by omega⟩ : Fin m).castSucc := by
        simp [Fin.ext_iff]
      have n12 : (⟨1, by omega⟩ : Fin m).castSucc ≠ (⟨2, by omega⟩ : Fin m).castSucc := by
        simp [Fin.ext_iff]
      exact P07_no_triple (hi' ⟨0, by omega⟩) (hi' ⟨1, by omega⟩) (hi' ⟨2, by omega⟩) hec
        (hanti _ _ n01) (hanti _ _ n01.symm) (hanti _ _ n02) (hanti _ _ n02.symm)
        (hanti _ _ n12) (hanti _ _ n12.symm)
    · have hall : ∀ j, σ j ⊆ (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb := by
        intro j
        induction j using Fin.lastCases with
        | last => exact hσL
        | cast k => exact (hi' k).trans (hDsub e hLe')
      apply hnotuniv
      have : (f ⟨_, huD⟩).val = Finset.univ := by
        ext j
        simp only [Finset.mem_univ, iff_true]
        exact (hσ j _).mpr (hall j)
      rw [← this]
      exact (f _).property
  have hone : ∀ j, (σ j).card = 1 := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨d, h1, h2, h3⟩ := hcard2 ⟨0, by omega⟩
      exact P07_pair_card h2 h1 h3 (hanti _ _ (Fin.castSucc_ne_last _).symm)
        (hanti _ _ (Fin.castSucc_ne_last _))
    | cast i =>
      obtain ⟨d, h1, h2, h3⟩ := hcard2 i
      exact P07_pair_card h1 h2 h3 (hanti _ _ (Fin.castSucc_ne_last _))
        (hanti _ _ (Fin.castSucc_ne_last _).symm)
  choose π hπ using fun j => Finset.card_eq_one.mp (hone j)
  have hπinj : Function.Injective π := by
    intro a b hab
    by_contra hne
    exact hanti a b hne (by rw [hπ a, hπ b, hab])
  have hπsurj : Function.Surjective π := Finite.surjective_of_injective hπinj
  have hfπ : ∀ d j, j ∈ (f d).val ↔ π j ∈ d.val := fun d j => by
    rw [hσ j d, hπ j, Finset.singleton_subset_iff]
  have hfinj : Function.Injective f := by
    intro d1 d2 h
    apply Subtype.ext
    ext x
    obtain ⟨j, rfl⟩ := hπsurj x
    rw [← hfπ, ← hfπ, h]
  let E := Equiv.ofBijective f ⟨hfinj, hsurj⟩
  refine ⟨E.symm, ?_, ?_⟩
  · intro T hT
    obtain ⟨hT1 | ⟨s, rfl⟩, hTne⟩ := hT
    · subst hT1
      refine ⟨Or.inl Set.preimage_empty, ?_⟩
      intro h
      have : (⟨∅, hemptyC⟩ : ↥(singletonSunflower C)) ∈
          (fun c => E.symm c) ⁻¹' (∅ : Set ↥(singletonSunflower D)) := h ▸ Set.mem_univ _
      exact this
    · refine ⟨Or.inr ⟨Finset.univ.filter (fun j => π j ∈ s), ?_⟩, ?_⟩
      · ext c
        simp only [Set.mem_preimage, Trunk, Set.mem_setOf_eq]
        have hc : f (E.symm c) = c := E.apply_symm_apply c
        constructor
        · intro h j hj
          rw [Finset.mem_filter] at hj
          rw [← hc, hfπ]
          exact h hj.2
        · intro h x hx
          obtain ⟨j, rfl⟩ := hπsurj x
          rw [← hfπ, hc]
          exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      · intro h
        apply hTne
        ext d
        simp only [Set.mem_univ, iff_true]
        have h1 : f d ∈ (fun c => E.symm c) ⁻¹' Trunk (singletonSunflower D) s := h ▸ Set.mem_univ _
        have h3 : E.symm (f d) = d := E.symm_apply_apply d
        simpa [Set.mem_preimage, h3] using h1
  · have : (fun d => E.symm.symm d) = f := by
      funext d
      rfl
    rw [this]
    exact hf
