-- Prove2me | solution 2 for Abuhlail2026.ex_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T02:13:24.509849+00:00
-- url     : https://prove2.me/submissions/157c3b7f-f539-446d-959f-3350aaf2a556

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Lane181Abu

open Abuhlail2026

theorem hcomm_ : ∀ a b : Fin 6, SN5.mul a b = SN5.mul b a := by decide
theorem hmul5l : ∀ x : Fin 6, SN5.mul 5 x = x := by decide
theorem hmul5r : ∀ x : Fin 6, SN5.mul x 5 = x := by decide
theorem hmul0 : ∀ x : Fin 6, SN5.mul 0 x = 0 := by decide
theorem hmul_cases : ∀ s a : Fin 6, a ≠ 5 → SN5.mul s a = 0 ∨ SN5.mul s a = a := by decide
theorem hadd5 : ∀ a : Fin 6, SN5.add 5 a = 5 := by decide

/-- Ideal classification: univ, or a join-subsemigroup of {0..4} containing 0. -/
theorem hid_ : ∀ I : Set (Fin 6), SN5.IsIdeal I ↔
    I = Set.univ ∨ (I ⊆ {0, 1, 2, 3, 4} ∧ 0 ∈ I ∧ ∀ x ∈ I, ∀ y ∈ I, SN5.add x y ∈ I) := by
  intro I
  constructor
  · intro hI
    obtain ⟨hne, hadd, hmul⟩ := hI
    by_cases h5 : (5 : Fin 6) ∈ I
    · left
      ext x
      constructor
      · intro _; exact Set.mem_univ x
      · intro _
        have hy := (hmul x 5 h5).2
        rwa [hmul5l x] at hy
    · right
      refine ⟨?_, ?_, hadd⟩
      · intro x hx
        fin_cases x <;> simp_all
      · obtain ⟨x, hx⟩ := hne
        have h0x := (hmul 0 x hx).1
        rwa [hmul0 x] at h0x
  · rintro (rfl | ⟨hsub, h0, hadd⟩)
    · exact ⟨⟨0, Set.mem_univ 0⟩, fun a _ b _ => Set.mem_univ _,
        fun s a _ => ⟨Set.mem_univ _, Set.mem_univ _⟩⟩
    · have ha5 : ∀ a ∈ I, a ≠ 5 := by
        intro a ha ha5
        subst ha5
        have := hsub ha
        simp at this
      refine ⟨⟨0, h0⟩, hadd, fun s a ha => ⟨?_, ?_⟩⟩
      · rcases hmul_cases s a (ha5 a ha) with h | h
        · rw [h]; exact h0
        · rw [h]; exact ha
      · rw [hcomm_ a s]
        rcases hmul_cases s a (ha5 a ha) with h | h
        · rw [h]; exact h0
        · rw [h]; exact ha

theorem hid_conc : ∀ I : Set (Fin 6), I ⊆ {0, 1, 2, 3, 4} → 0 ∈ I →
    (∀ x ∈ I, ∀ y ∈ I, SN5.add x y ∈ I) → SN5.IsIdeal I :=
  fun I hs h0 hj => (hid_ I).mpr (Or.inr ⟨hs, h0, hj⟩)

theorem sub_top : ∀ (A : Set (Fin 6)), A = {0} ∨ A = {0, 1} ∨ A = {0, 2} ∨ A = {0, 1, 3} ∨
    A = {0, 1, 2, 3, 4} → A ⊆ {0, 1, 2, 3, 4} := by
  intro A h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> intro x hx <;> fin_cases x <;> simp_all

theorem hid02 : SN5.IsIdeal ({0, 2} : Set (Fin 6)) :=
  hid_conc _ (sub_top _ (Or.inr (Or.inr (Or.inl rfl)))) (by simp) (by decide)
theorem hid04 : SN5.IsIdeal ({0, 4} : Set (Fin 6)) :=
  hid_conc _ (by intro x hx; fin_cases x <;> simp_all) (by simp) (by decide)
theorem hid013 : SN5.IsIdeal ({0, 1, 3} : Set (Fin 6)) :=
  hid_conc _ (sub_top _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by simp) (by decide)
theorem hid0134 : SN5.IsIdeal ({0, 1, 3, 4} : Set (Fin 6)) :=
  hid_conc _ (by intro x hx; fin_cases x <;> simp_all) (by simp) (by decide)
theorem hid014 : SN5.IsIdeal ({0, 1, 4} : Set (Fin 6)) :=
  hid_conc _ (by intro x hx; fin_cases x <;> simp_all) (by simp) (by decide)
theorem hid01 : SN5.IsIdeal ({0, 1} : Set (Fin 6)) :=
  hid_conc _ (sub_top _ (Or.inr (Or.inl rfl))) (by simp) (by decide)
theorem hid0 : SN5.IsIdeal ({0} : Set (Fin 6)) :=
  hid_conc _ (sub_top _ (Or.inl rfl)) (by simp) (by decide)
theorem htop5 : SN5.IsIdeal ({0, 1, 2, 3, 4} : Set (Fin 6)) :=
  hid_conc _ (sub_top _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (by simp) (by decide)
theorem hU : SN5.IsIdeal (Set.univ : Set (Fin 6)) := (hid_ _).mpr (Or.inl rfl)

/-- subClosure-inclusion keys: decidable ∀-Fin facts (no 216-case fin_cases/simp_all). -/
theorem key0 : ∀ s a a' : Fin 6, a ∈ ({0} : Set (Fin 6)) → a' ∈ ({0} : Set (Fin 6)) →
    SN5.add s a = a' → s ∈ ({0} : Set (Fin 6)) := by decide
theorem key01 : ∀ s a a' : Fin 6, a ∈ ({0, 1} : Set (Fin 6)) → a' ∈ ({0, 1} : Set (Fin 6)) →
    SN5.add s a = a' → s ∈ ({0, 1} : Set (Fin 6)) := by decide
theorem key02 : ∀ s a a' : Fin 6, a ∈ ({0, 2} : Set (Fin 6)) → a' ∈ ({0, 2} : Set (Fin 6)) →
    SN5.add s a = a' → s ∈ ({0, 2} : Set (Fin 6)) := by decide
theorem key013 : ∀ s a a' : Fin 6, a ∈ ({0, 1, 3} : Set (Fin 6)) → a' ∈ ({0, 1, 3} : Set (Fin 6)) →
    SN5.add s a = a' → s ∈ ({0, 1, 3} : Set (Fin 6)) := by decide
theorem keytop : ∀ s a a' : Fin 6, a ∈ ({0, 1, 2, 3, 4} : Set (Fin 6)) →
    a' ∈ ({0, 1, 2, 3, 4} : Set (Fin 6)) →
    SN5.add s a = a' → s ∈ ({0, 1, 2, 3, 4} : Set (Fin 6)) := by decide

theorem hkideal_ : ∀ I : Set (Fin 6), SN5.IsKIdeal I ↔
    I = {0} ∨ I = {0, 1} ∨ I = {0, 2} ∨ I = {0, 1, 3} ∨ I = {0, 1, 2, 3, 4} ∨
      I = Set.univ := by
  intro I
  constructor
  · intro hK
    have hsubP := hK.2.2
    rcases (hid_ I).mp hK.1 with hUeq | ⟨hsub5, h0, hadd⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hUeq))))
    · have h5I : (5 : Fin 6) ∉ I := by
        intro hh
        have := hsub5 hh
        simp at this
      by_cases h1 : (1 : Fin 6) ∈ I <;> by_cases h2 : (2 : Fin 6) ∈ I <;>
        by_cases h3 : (3 : Fin 6) ∈ I <;> by_cases h4 : (4 : Fin 6) ∈ I
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        ext x; fin_cases x <;> simp_all
      · have e : SN5.add (1 : Fin 6) 2 = 4 := by decide
        have hmem4 := hadd 1 h1 2 h2
        rw [e] at hmem4
        exact absurd hmem4 h4
      · exact absurd (hsubP ⟨4, h4, 4, h4, by decide⟩) h3
      · have e : SN5.add (1 : Fin 6) 2 = 4 := by decide
        have := hadd 1 h1 2 h2
        rw [e] at this
        exact absurd this h4
      · exact absurd (hsubP ⟨4, h4, 4, h4, by decide⟩) h2
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        ext x; fin_cases x <;> simp_all
      · exact absurd (hsubP ⟨4, h4, 4, h4, by decide⟩) h3
      · refine Or.inr (Or.inl ?_)
        ext x; fin_cases x <;> simp_all
      · exact absurd (hsubP ⟨4, h4, 4, h4, by decide⟩) h1
      · have e : SN5.add (2 : Fin 6) 3 = 4 := by decide
        have := hadd 2 h2 3 h3
        rw [e] at this
        exact absurd this h4
      · exact absurd (hsubP ⟨4, h4, 4, h4, by decide⟩) h1
      · refine Or.inr (Or.inr (Or.inl ?_))
        ext x; fin_cases x <;> simp_all
      · exact absurd (hsubP ⟨4, h4, 4, h4, by decide⟩) h1
      · exact absurd (hsubP ⟨3, h3, 3, h3, by decide⟩) h1
      · exact absurd (hsubP ⟨4, h4, 4, h4, by decide⟩) h1
      · refine Or.inl ?_
        ext x; fin_cases x <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨hid0, ⟨0, by simp⟩, fun s hs => by
        obtain ⟨a, ha, a', ha', heq⟩ := hs
        exact key0 s a a' ha ha' heq⟩
    · exact ⟨hid01, ⟨0, by simp⟩, fun s hs => by
        obtain ⟨a, ha, a', ha', heq⟩ := hs
        exact key01 s a a' ha ha' heq⟩
    · exact ⟨hid02, ⟨0, by simp⟩, fun s hs => by
        obtain ⟨a, ha, a', ha', heq⟩ := hs
        exact key02 s a a' ha ha' heq⟩
    · exact ⟨hid013, ⟨0, by simp⟩, fun s hs => by
        obtain ⟨a, ha, a', ha', heq⟩ := hs
        exact key013 s a a' ha ha' heq⟩
    · exact ⟨htop5, ⟨0, by simp⟩, fun s hs => by
        obtain ⟨a, ha, a', ha', heq⟩ := hs
        exact keytop s a a' ha ha' heq⟩
    · exact ⟨hU, ⟨0, Set.mem_univ 0⟩, fun s _ => Set.mem_univ s⟩

theorem hne_top5 : ({0, 1, 2, 3, 4} : Set (Fin 6)) ≠ Set.univ := by
  intro h
  have : (5 : Fin 6) ∈ ({0, 1, 2, 3, 4} : Set (Fin 6)) := h.symm ▸ Set.mem_univ 5
  simp at this

theorem hmaximal_ : ∀ m : Set (Fin 6), SN5.IsMaximal m ↔ m = {0, 1, 2, 3, 4} := by
  intro m
  constructor
  · intro hm
    have hsub : m ⊆ ({0, 1, 2, 3, 4} : Set (Fin 6)) := by
      intro x hx
      rcases (hid_ m).mp hm.1 with hU | ⟨hsub5, -, -⟩
      · exact absurd hU hm.2.1
      · exact hsub5 hx
    rcases hm.2.2 _ htop5 hsub with h | h
    · exact h.symm
    · exact absurd h hne_top5
  · intro hm
    subst hm
    refine ⟨htop5, hne_top5, ?_⟩
    intro K hK hsubK
    rcases (hid_ K).mp hK with hU | ⟨hsub5, -, -⟩
    · exact Or.inr hU
    · left

      ext x
      constructor
      · intro hx; exact hsub5 hx
      · intro hx
        fin_cases x
        · exact hsubK (by simp)
        · exact hsubK (by simp)
        · exact hsubK (by simp)
        · exact hsubK (by simp)
        · exact hsubK (by simp)
        · simp at hx

theorem hk013_or : ∀ K : Set (Fin 6), SN5.IsKIdeal K →
    K ⊆ ({0, 1, 3} : Set (Fin 6)) ∨ (2 : Fin 6) ∈ K := by
  intro K hK
  rcases (hkideal_ K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by intro x hx; fin_cases x <;> simp_all)
  · exact Or.inl (by intro x hx; fin_cases x <;> simp_all)
  · exact Or.inr (by simp)
  · exact Or.inl (by intro x hx; fin_cases x <;> simp_all)
  · exact Or.inr (by simp)
  · exact Or.inr (Set.mem_univ 2)

theorem hSKI : SN5.IsStronglyKIrreducible {0, 1, 3} := by
  refine ⟨(hkideal_ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    by intro h; have : (2 : Fin 6) ∈ ({0, 1, 3} : Set (Fin 6)) := h.symm ▸ Set.mem_univ 2
       simp at this, ?_⟩
  intro I J hI hJ hsub
  rcases hk013_or I hI with h | h
  · exact Or.inl h
  · rcases hk013_or J hJ with h' | h'
    · exact Or.inr h'
    · exfalso
      have h2mem := hsub ⟨h, h'⟩
      simp at h2mem

theorem hnotSI : ¬ SN5.IsStronglyIrreducible {0, 1, 3} := by
  intro h
  have hsub : ({0, 2} ∩ {0, 1, 3, 4} : Set (Fin 6)) ⊆ {0, 1, 3} := by
    intro x hx
    fin_cases x <;> simp_all
  rcases h.2.2 _ _ hid02 hid0134 hsub with h2 | h4
  · have : (2 : Fin 6) ∈ ({0, 1, 3} : Set (Fin 6)) := h2 (by simp)
    simp at this
  · have : (4 : Fin 6) ∈ ({0, 1, 3} : Set (Fin 6)) := h4 (by simp)
    simp at this

theorem hk01_helper : ∀ K : Set (Fin 6), SN5.IsKIdeal K → (1 : Fin 6) ∈ K →
    K = {0, 1} ∨ (3 : Fin 6) ∈ K := by
  intro K hK h1
  rcases (hkideal_ K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl
  · simp at h1
  · exact Or.inl rfl
  · simp at h1
  · exact Or.inr (by simp)
  · exact Or.inr (by simp)
  · exact Or.inr (Set.mem_univ 3)

theorem hKI : SN5.IsKIrreducible {0, 1} := by
  refine ⟨(hkideal_ _).mpr (Or.inr (Or.inl rfl)),
    by intro h; have : (2 : Fin 6) ∈ ({0, 1} : Set (Fin 6)) := h.symm ▸ Set.mem_univ 2
       simp at this, ?_⟩
  intro I J hI hJ hinter
  have h1mem : (1 : Fin 6) ∈ I ∩ J := by
    rw [hinter]; simp
  rcases hk01_helper I hI h1mem.1 with hIeq | hI3
  · exact Or.inl hIeq
  · rcases hk01_helper J hJ h1mem.2 with hJeq | hJ3
    · exact Or.inr hJeq
    · exfalso
      have h3mem : (3 : Fin 6) ∈ I ∩ J := ⟨hI3, hJ3⟩
      rw [hinter] at h3mem
      simp at h3mem

theorem hnotI : ¬ SN5.IsIrreducible {0, 1} := by
  intro h
  have hinter : ({0, 1, 3} ∩ {0, 1, 4} : Set (Fin 6)) = {0, 1} := by
    ext x; fin_cases x <;> simp
  rcases h.2.2 _ _ hid013 hid014 hinter with heq | heq
  · have : (3 : Fin 6) ∈ ({0, 1} : Set (Fin 6)) := heq.symm ▸ (show (3 : Fin 6) ∈ ({0, 1, 3} : Set (Fin 6)) by simp)
    simp at this
  · have : (4 : Fin 6) ∈ ({0, 1} : Set (Fin 6)) := heq.symm ▸ (show (4 : Fin 6) ∈ ({0, 1, 4} : Set (Fin 6)) by simp)
    simp at this

theorem hsc0 : SN5.subClosure ({0} : Set (Fin 6)) = {0} := by
  ext s
  constructor
  · rintro ⟨a, ha, a', ha', heq⟩
    exact key0 s a a' ha ha' heq
  · intro hs
    simp only [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨0, by simp, 0, by simp, by decide⟩

theorem hsubne : SN5.subClosure ({0, 2} ∩ {0, 4}) ≠
    SN5.subClosure {0, 2} ∩ SN5.subClosure {0, 4} := by
  intro hEq
  have hinter : ({0, 2} ∩ {0, 4} : Set (Fin 6)) = {0} := by
    ext x; fin_cases x <;> simp
  have h2R : (2 : Fin 6) ∈ SN5.subClosure {0, 2} ∩ SN5.subClosure {0, 4} :=
    ⟨⟨0, by simp, 2, by simp, by decide⟩, ⟨4, by simp, 4, by simp, by decide⟩⟩
  rw [← hEq, hinter, hsc0] at h2R
  simp at h2R

theorem hnotBi : ¬ SN5.IsBiNucleus := by
  intro hBi
  exact hsubne (hBi _ _ hid02 hid04)

theorem hKB : SN5.IsKBounded := by
  intro I hI hne hUeq
  rcases (hid_ I).mp hI with hU | ⟨hsub5, -, -⟩
  · exact hne hU
  · have h5mem : (5 : Fin 6) ∈ SN5.subClosure I := hUeq.symm ▸ Set.mem_univ 5
    obtain ⟨a, ha, a', ha', heq⟩ := h5mem
    rw [hadd5 a] at heq
    rw [← heq] at ha'
    have := hsub5 ha'
    simp at this

theorem hMaxSub : SN5.IsMaxSubtractive := by
  intro m hm
  have hm5 : m = {0, 1, 2, 3, 4} := (hmaximal_ m).mp hm
  subst hm5
  refine ⟨⟨0, by simp⟩, ?_⟩
  intro s hs
  obtain ⟨a, ha, a', ha', heq⟩ := hs
  exact keytop s a a' ha ha' heq

theorem ex_4_3_181 :
    SN5.IsCommutative ∧ SN5.IsUnital ∧
      (∀ I, SN5.IsIdeal I ↔
        I = Set.univ ∨ (I ⊆ {0, 1, 2, 3, 4} ∧ 0 ∈ I ∧ ∀ x ∈ I, ∀ y ∈ I, SN5.add x y ∈ I)) ∧
      (∀ I, SN5.IsKIdeal I ↔ I = {0} ∨ I = {0, 1} ∨ I = {0, 2} ∨ I = {0, 1, 3} ∨
        I = {0, 1, 2, 3, 4} ∨ I = Set.univ) ∧
      (∀ m, SN5.IsMaximal m ↔ m = {0, 1, 2, 3, 4}) ∧
      SN5.IsStronglyKIrreducible {0, 1, 3} ∧ ¬ SN5.IsStronglyIrreducible {0, 1, 3} ∧
      SN5.IsKIrreducible {0, 1} ∧ ¬ SN5.IsIrreducible {0, 1} ∧
      SN5.subClosure ({0, 2} ∩ {0, 4}) ≠ SN5.subClosure {0, 2} ∩ SN5.subClosure {0, 4} ∧
      ¬ SN5.IsBiNucleus ∧ SN5.IsKBounded ∧ SN5.IsMaxSubtractive :=
  ⟨hcomm_, ⟨5, fun x => ⟨hmul5l x, hmul5r x⟩⟩, hid_, hkideal_, hmaximal_, hSKI, hnotSI,
    hKI, hnotI, hsubne, hnotBi, hKB, hMaxSub⟩

end Lane181Abu

theorem solution :
    Abuhlail2026.SN5.IsCommutative ∧ Abuhlail2026.SN5.IsUnital ∧
      (∀ I, Abuhlail2026.SN5.IsIdeal I ↔
        I = Set.univ ∨ (I ⊆ {0, 1, 2, 3, 4} ∧ 0 ∈ I ∧ ∀ x ∈ I, ∀ y ∈ I, Abuhlail2026.SN5.add x y ∈ I)) ∧
      (∀ I, Abuhlail2026.SN5.IsKIdeal I ↔ I = {0} ∨ I = {0, 1} ∨ I = {0, 2} ∨ I = {0, 1, 3} ∨
        I = {0, 1, 2, 3, 4} ∨ I = Set.univ) ∧
      (∀ m, Abuhlail2026.SN5.IsMaximal m ↔ m = {0, 1, 2, 3, 4}) ∧
      Abuhlail2026.SN5.IsStronglyKIrreducible {0, 1, 3} ∧
      ¬ Abuhlail2026.SN5.IsStronglyIrreducible {0, 1, 3} ∧
      Abuhlail2026.SN5.IsKIrreducible {0, 1} ∧ ¬ Abuhlail2026.SN5.IsIrreducible {0, 1} ∧
      Abuhlail2026.SN5.subClosure ({0, 2} ∩ {0, 4}) ≠
        Abuhlail2026.SN5.subClosure {0, 2} ∩ Abuhlail2026.SN5.subClosure {0, 4} ∧
      ¬ Abuhlail2026.SN5.IsBiNucleus ∧ Abuhlail2026.SN5.IsKBounded ∧
      Abuhlail2026.SN5.IsMaxSubtractive :=
  Lane181Abu.ex_4_3_181
