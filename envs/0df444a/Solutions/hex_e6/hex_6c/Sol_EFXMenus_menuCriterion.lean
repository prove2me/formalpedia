-- Prove2me | solution 1 for EFXMenus.menuCriterion
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T15:20:12.356851+00:00
-- url     : https://prove2.me/submissions/66703a8a-5e34-4961-a079-b242f131bf9b

import Definitions.hex_c7.hex_cb.Def_EFXMenusModel
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

open EFXMenus

private def step {m : ℕ} (S : Finset (Allocation m)) : Finset (Allocation m) :=
  S.filter (fun A => ∀ i : Fin 3, ∀ g ∈ A i.castSucc, ∃ B ∈ S, (A i.castSucc).erase g ⊆ B 3)

private def iterStep {m : ℕ} (R : Finset (Allocation m)) : ℕ → Finset (Allocation m)
  | 0 => R
  | k + 1 => step (iterStep R k)

private lemma iterStep_subset_succ {m : ℕ} (R : Finset (Allocation m)) (k : ℕ) :
    iterStep R (k + 1) ⊆ iterStep R k :=
  Finset.filter_subset _ _

private lemma iterStep_anti {m : ℕ} (R : Finset (Allocation m)) {k1 k2 : ℕ} (h : k1 ≤ k2) :
    iterStep R k2 ⊆ iterStep R k1 := by
  induction k2 with
  | zero =>
    have : k1 = 0 := by omega
    subst this; exact Finset.Subset.rfl
  | succ k2 ih =>
    by_cases heq : k1 = k2 + 1
    · subst heq; exact Finset.Subset.rfl
    · exact Finset.Subset.trans (iterStep_subset_succ R k2) (ih (by omega))

theorem _root_.solution {m : ℕ} (R : Finset (Allocation m)) :
    (∃ S ⊆ R, Closed S) ↔
    ∀ u : Bundle m → ℝ, Monotone u → ∃ A ∈ R, Test A 3 u := by
  constructor
  · rintro ⟨S, hSR, hS⟩ u hu
    obtain ⟨A, hAS, hAmax⟩ := Finset.exists_max_image S (fun B => u (B 3)) hS.1
    refine ⟨A, hSR hAS, fun j g hg => ?_⟩
    by_cases hj : j = 3
    · subst hj
      exact hu (Finset.erase_subset g (A 3))
    · have hjlt : j.val < 3 := by omega
      let i : Fin 3 := ⟨j.val, hjlt⟩
      have hjeq : j = i.castSucc := Fin.ext rfl
      rw [hjeq] at hg ⊢
      obtain ⟨B, hBS, hsub⟩ := hS.2 A hAS i g hg
      exact le_trans (hu hsub) (hAmax B hBS)
  · intro htest
    have hfix : ∃ k ≤ R.card, iterStep R (k + 1) = iterStep R k := by
      by_contra hno
      push Not at hno
      have hdec : ∀ k ≤ R.card + 1, (iterStep R k).card + k ≤ R.card := by
        intro k
        induction k with
        | zero => intro _; simp [iterStep]
        | succ k ih =>
          intro hk
          have hne : iterStep R (k + 1) ≠ iterStep R k := hno k (by omega)
          have hss : iterStep R (k + 1) ⊂ iterStep R k :=
            Finset.ssubset_iff_subset_ne.mpr ⟨iterStep_subset_succ R k, hne⟩
          have hlt : (iterStep R (k + 1)).card < (iterStep R k).card := Finset.card_lt_card hss
          have hprev := ih (by omega)
          omega
      have := hdec (R.card + 1) le_rfl
      omega
    obtain ⟨k0, _, hk0⟩ := hfix
    by_cases hne : (iterStep R k0).Nonempty
    · refine ⟨iterStep R k0, iterStep_anti R (Nat.zero_le k0), hne, ?_⟩
      intro A hA i g hg
      have hA' : A ∈ step (iterStep R k0) := by rwa [← hk0] at hA
      exact (Finset.mem_filter.mp hA').2 i g hg
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      let rank : Allocation m → ℕ := fun A =>
        if h : ((Finset.range (k0 + 1)).filter (fun k => A ∈ iterStep R k)).Nonempty then
          ((Finset.range (k0 + 1)).filter (fun k => A ∈ iterStep R k)).max' h
        else 0
      have hrank_mem : ∀ A ∈ R, A ∈ iterStep R (rank A) := by
        intro A hA
        have hneA : ((Finset.range (k0 + 1)).filter (fun k => A ∈ iterStep R k)).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hA⟩⟩
        dsimp [rank]
        rw [dif_pos hneA]
        exact (Finset.mem_filter.mp (Finset.max'_mem _ hneA)).2
      have hrank_lt : ∀ A ∈ R, rank A < k0 := by
        intro A hA
        have hneA : ((Finset.range (k0 + 1)).filter (fun k => A ∈ iterStep R k)).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hA⟩⟩
        have hle : rank A < k0 + 1 := by
          dsimp [rank]; rw [dif_pos hneA]
          exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hneA)).1
        have hne_k0 : rank A ≠ k0 := by
          intro heq
          have := hrank_mem A hA
          rw [heq, hne] at this
          exact Finset.notMem_empty A this
        omega
      have hrank_not_succ : ∀ A ∈ R, A ∉ iterStep R (rank A + 1) := by
        intro A hA hmem
        have hneA : ((Finset.range (k0 + 1)).filter (fun k => A ∈ iterStep R k)).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hA⟩⟩
        have hlt := hrank_lt A hA
        have hmem_filt : rank A + 1 ∈ (Finset.range (k0 + 1)).filter (fun k => A ∈ iterStep R k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
        have hle : rank A + 1 ≤ ((Finset.range (k0 + 1)).filter (fun k => A ∈ iterStep R k)).max' hneA :=
          Finset.le_max' _ _ hmem_filt
        have hr : rank A = ((Finset.range (k0 + 1)).filter (fun k => A ∈ iterStep R k)).max' hneA := by
          dsimp [rank]; rw [dif_pos hneA]
        omega
      let T : Bundle m → Finset (Allocation m) := fun X => R.filter (fun B => X ⊆ B 3)
      let u : Bundle m → ℝ := fun X =>
        if h : (T X).Nonempty then -((((T X).image rank).max' (h.image rank) : ℕ) : ℝ) else 1
      have hu_mono : Monotone u := by
        intro X Y hXY
        have hsubT : T Y ⊆ T X := by
          intro B hB
          rw [Finset.mem_filter] at hB ⊢
          exact ⟨hB.1, Finset.Subset.trans hXY hB.2⟩
        dsimp [u]
        by_cases hY : (T Y).Nonempty
        · have hX : (T X).Nonempty := hY.mono hsubT
          rw [dif_pos hX, dif_pos hY]
          have hmax_le : ((T Y).image rank).max' (hY.image rank) ≤ ((T X).image rank).max' (hX.image rank) := by
            apply Finset.max'_le
            intro r hr
            exact Finset.le_max' _ r (Finset.image_subset_image hsubT hr)
          have hmax_le_R : (((T Y).image rank).max' (hY.image rank) : ℝ) ≤
              (((T X).image rank).max' (hX.image rank) : ℝ) := by exact_mod_cast hmax_le
          linarith
        · rw [dif_neg hY]
          split_ifs with hX
          · have : (0 : ℝ) ≤ (((T X).image rank).max' (hX.image rank) : ℝ) := Nat.cast_nonneg _
            linarith
          · exact le_rfl
      obtain ⟨A, hAR, hAtest⟩ := htest u hu_mono
      have hA_in : A ∈ iterStep R (rank A) := hrank_mem A hAR
      have hA_out : A ∉ step (iterStep R (rank A)) := hrank_not_succ A hAR
      rw [step, Finset.mem_filter] at hA_out
      push Not at hA_out
      obtain ⟨i, g, hg, hnoB⟩ := hA_out hA_in
      set X := (A i.castSucc).erase g
      have hle_u : u X ≤ u (A 3) := hAtest i.castSucc g hg
      have hTA3 : (T (A 3)).Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hAR, Finset.Subset.rfl⟩⟩
      have huA3 : u (A 3) ≤ -(rank A : ℝ) := by
        dsimp [u]
        rw [dif_pos hTA3]
        have hmem_img : rank A ∈ (T (A 3)).image rank :=
          Finset.mem_image_of_mem rank (Finset.mem_filter.mpr ⟨hAR, Finset.Subset.rfl⟩)
        have hle_max : rank A ≤ ((T (A 3)).image rank).max' (hTA3.image rank) :=
          Finset.le_max' _ _ hmem_img
        have : (rank A : ℝ) ≤ (((T (A 3)).image rank).max' (hTA3.image rank) : ℝ) := by exact_mod_cast hle_max
        linarith
      by_cases hTX : (T X).Nonempty
      · have hmax_mem := Finset.max'_mem ((T X).image rank) (hTX.image rank)
        obtain ⟨B, hBTX, hBrank⟩ := Finset.mem_image.mp hmax_mem
        rw [Finset.mem_filter] at hBTX
        have hBnot : B ∉ iterStep R (rank A) := fun hB => hnoB B hB hBTX.2
        have hBlt : rank B < rank A := by
          by_contra hge
          have hsub_iter : iterStep R (rank B) ⊆ iterStep R (rank A) := iterStep_anti R (by omega)
          exact hBnot (hsub_iter (hrank_mem B hBTX.1))
        have huX : u X = -(rank B : ℝ) := by
          dsimp [u]
          rw [dif_pos hTX, hBrank]
        have hBlt_R : (rank B : ℝ) < (rank A : ℝ) := by exact_mod_cast hBlt
        linarith
      · have huX : u X = 1 := by dsimp [u]; rw [dif_neg hTX]
        have : (0 : ℝ) ≤ (rank A : ℝ) := Nat.cast_nonneg _
        linarith
