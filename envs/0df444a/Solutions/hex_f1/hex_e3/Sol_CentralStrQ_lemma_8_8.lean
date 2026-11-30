-- Prove2me | solution 1 for CentralStrQ.lemma_8_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:27:50.482129+00:00
-- url     : https://prove2.me/submissions/2dd6568e-b2c6-4a48-9af6-daa9bf1876fd

import Mathlib
import Definitions.hex_d5.hex_40.Def_CentralStrQ_LCPProfile

set_option autoImplicit false

open CentralStrQ

namespace CSQ88

theorem rangeMin_le {A : List ℕ} {h i k : ℕ} (hk1 : h ≤ k) (hk2 : k < i) :
    rangeMin A h i ≤ seqAt A k := by
  unfold rangeMin
  have hne : (Finset.Ico h i).Nonempty := ⟨k, Finset.mem_Ico.2 ⟨hk1, hk2⟩⟩
  rw [dif_pos hne]
  exact Finset.inf'_le _ (Finset.mem_Ico.2 ⟨hk1, hk2⟩)

theorem le_rangeMin {A : List ℕ} {h i v : ℕ} (hhi : h < i)
    (H : ∀ k, h ≤ k → k < i → v ≤ seqAt A k) : v ≤ rangeMin A h i := by
  unfold rangeMin
  have hne : (Finset.Ico h i).Nonempty := ⟨h, Finset.mem_Ico.2 ⟨le_rfl, hhi⟩⟩
  rw [dif_pos hne]
  exact Finset.le_inf' _ _ (fun k hk => by
    rw [Finset.mem_Ico] at hk; exact H k hk.1 hk.2)

theorem exists_rangeMin {A : List ℕ} {h i : ℕ} (hhi : h < i) :
    ∃ k, h ≤ k ∧ k < i ∧ rangeMin A h i = seqAt A k := by
  unfold rangeMin
  have hne : (Finset.Ico h i).Nonempty := ⟨h, Finset.mem_Ico.2 ⟨le_rfl, hhi⟩⟩
  rw [dif_pos hne]
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_inf' hne (seqAt A)
  rw [Finset.mem_Ico] at hk
  exact ⟨k, hk.1, hk.2, he⟩

theorem rangeMin_mono {A : List ℕ} {h i g y : ℕ} (hg : h ≤ g) (hy : y ≤ i) (hgy : g < y) :
    rangeMin A h i ≤ rangeMin A g y :=
  le_rangeMin hgy (fun _ hk1 hk2 => rangeMin_le (le_trans hg hk1) (lt_of_lt_of_le hk2 hy))

theorem prefixPred_spec {α : Type} [DecidableEq α] (W : List (List α)) (j : ℕ) (X : List α)
    (h : ℕ) (hh : X <+: strAt W h) (h1 : 1 ≤ h) (hj : h ≤ j) :
    ∃ g : ℕ, prefixPred W j X = (g : WithBot ℕ) ∧ h ≤ g ∧ 1 ≤ g ∧ g ≤ j ∧ X <+: strAt W g ∧
      ∀ t, g < t → t ≤ j → ¬ X <+: strAt W t := by
  set s := (Finset.Icc 1 j).filter fun i => X <+: strAt W i with hs
  have hmem : h ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨h1, hj⟩, hh⟩
  have hne : s.Nonempty := ⟨h, hmem⟩
  have hgm0 : s.max' hne ∈ (Finset.Icc 1 j).filter fun i => X <+: strAt W i :=
    Finset.max'_mem s hne
  have hgm := Finset.mem_filter.1 hgm0
  rw [Finset.mem_Icc] at hgm
  refine ⟨s.max' hne, ?_, s.le_max' h hmem, hgm.1.1, hgm.1.2, hgm.2, ?_⟩
  · unfold prefixPred; rw [← hs]; exact (Finset.coe_max' hne).symm
  · intro t ht1 ht2 htX
    have htm : t ∈ s := by
      rw [hs, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, ht2⟩, htX⟩
    have := s.le_max' t htm
    omega

end CSQ88

theorem solution {α : Type} [DecidableEq α] (W : List (List α)) (A : List ℕ)
    (hA : A.length = W.length - 1) (i p : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ W.length)
    (hp : p < (strAt W i).length) (h : ℕ) (hh : prefixSpecialPred W i (p + 1) = (h : WithBot ℕ)) :
    IsLeast {v : ℕ | ∃ y : ℕ, h < y ∧ y ≤ i ∧ (strAt W i).take p <+: strAt W y ∧
      v = profile A W y p} (profile A W i (p + 1)) := by
  classical
  have hprof : profile A W i (p + 1) = rangeMin A h i := by
    unfold profile; rw [hh]; rfl
  have hh' := hh
  unfold prefixSpecialPred prefixPred at hh'
  have hmem : h ∈ (Finset.Icc 1 (i - 1)).filter
      (fun j => (strAt W i).take (p + 1) <+: strAt W j) := Finset.mem_of_max hh'
  simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
  obtain ⟨⟨h1, hle⟩, hpre⟩ := hmem
  have hhi : h < i := by omega
  set P := (strAt W i).take p with hP
  have hPlen : P.length = p := by rw [hP, List.length_take]; omega
  have hPh : P <+: strAt W h := by
    have hPP : P <+: (strAt W i).take (p + 1) := by
      have := List.take_prefix p ((strAt W i).take (p + 1))
      rwa [List.take_take, min_eq_left (Nat.le_succ p)] at this
    exact hPP.trans hpre
  have key : ∀ y, h < y → P <+: strAt W y → ∃ g, h ≤ g ∧ g < y ∧
      profile A W y p = rangeMin A g y ∧ P <+: strAt W g ∧
      ∀ t, g < t → t < y → ¬ P <+: strAt W t := by
    intro y hy hPy
    have htake : (strAt W y).take p = P := by
      have := List.prefix_iff_eq_take.1 hPy
      rw [hPlen] at this; exact this.symm
    obtain ⟨g, hg, hhg, _, hgj, hgP, hgmax⟩ := CSQ88.prefixPred_spec W (y - 1) P h hPh h1 (by omega)
    refine ⟨g, hhg, by omega, ?_, hgP, fun t ht1 ht2 => hgmax t ht1 (by omega)⟩
    unfold profile prefixSpecialPred; rw [htake, hg]; rfl
  constructor
  · obtain ⟨k, hk1, hk2, hk⟩ := CSQ88.exists_rangeMin (A := A) hhi
    have hex : ∃ y, k < y ∧ y ≤ i ∧ P <+: strAt W y := ⟨i, hk2, le_rfl, List.take_prefix _ _⟩
    obtain ⟨hky, hyi, hPy⟩ := Nat.find_spec hex
    obtain ⟨g, hhg, hgy, hpy, hgP, _⟩ := key (Nat.find hex) (by omega) hPy
    have hgk : g ≤ k := by
      by_contra hc
      rw [not_le] at hc
      exact Nat.find_min hex hgy ⟨hc, by omega, hgP⟩
    refine ⟨Nat.find hex, by omega, hyi, hPy, ?_⟩
    rw [hprof, hpy]
    apply le_antisymm
    · exact CSQ88.rangeMin_mono hhg hyi hgy
    · rw [hk]; exact CSQ88.rangeMin_le hgk (by omega)
  · rintro v ⟨y, hy, hyi, hPy, rfl⟩
    obtain ⟨g, hhg, hgy, hpy, _, _⟩ := key y hy hPy
    rw [hprof, hpy]
    exact CSQ88.rangeMin_mono hhg hyi hgy
