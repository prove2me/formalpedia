-- Prove2me | solution 1 for LinearPathTuran.Exact.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T21:22:41.050935+00:00
-- url     : https://prove2.me/submissions/5d855f0d-d895-49b6-bc4c-e02184e047b2

import Mathlib
import Definitions.hex_6e.hex_7c.Def_LinearPathTuran_Exact_DeltaSystem

namespace LinearPathTuran.Exact

open Finset

/-- A proper set `S` lies in an intersection-closed `L` when every `y ∉ S` is cut off from `S`
by some member of `L`. -/
theorem mem_of_separated {k : ℕ} (L : Finset (Finset (Fin k)))
    (hcap : ∀ A ∈ L, ∀ B ∈ L, A ∩ B ∈ L) (S : Finset (Fin k)) (hS : S ≠ univ)
    (hsep : ∀ y, y ∉ S → ∃ B ∈ L, S ⊆ B ∧ y ∉ B) : S ∈ L := by
  classical
  have hne : (Sᶜ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]; exact hS
  choose! f hfL hSf hyf using hsep
  have hM : (Sᶜ).inf' hne f ∈ L :=
    Finset.inf'_induction hne f (p := fun B => B ∈ L) (fun a ha b hb => hcap a ha b hb)
      (fun y hy => hfL y (Finset.mem_compl.mp hy))
  have heq : (Sᶜ).inf' hne f = S := by
    apply le_antisymm
    · intro z hz
      by_contra hzS
      have := Finset.inf'_le f (Finset.mem_compl.mpr hzS) hz
      exact hyf z hzS this
    · exact Finset.le_inf' hne f (fun y hy => hSf y (Finset.mem_compl.mp hy))
  rw [← heq]; exact hM

/-- Below the rank, every set is covered by a member. -/
theorem covered_of_lt_rank {k : ℕ} (L : Finset (Finset (Fin k))) (D : Finset (Fin k))
    (hD : #D < rank L) : ∃ B ∈ L, D ⊆ B := by
  by_contra h
  push Not at h
  have : rank L ≤ #D := Nat.sInf_le ⟨D, rfl, fun B hB hDB => h B hB hDB⟩
  omega

theorem eq_erase_of_superset {k : ℕ} (B : Finset (Fin k)) (hB : B ≠ univ) (x : Fin k)
    (h : univ.erase x ⊆ B) : B = univ.erase x := by
  have hx : x ∉ B := by
    intro hx; apply hB; ext z
    simp only [mem_univ, iff_true]
    by_cases hz : z = x
    · exact hz ▸ hx
    · exact h (mem_erase.mpr ⟨hz, mem_univ z⟩)
  apply le_antisymm
  · intro z hz; exact mem_erase.mpr ⟨fun h => hx (h ▸ hz), mem_univ z⟩
  · exact h

end LinearPathTuran.Exact

open LinearPathTuran.Exact Finset in
theorem solution (k : ℕ) (hk : 3 ≤ k) (L : Finset (Finset (Fin k)))
    (hproper : ∀ A ∈ L, A ≠ univ) (hcap : ∀ A ∈ L, ∀ B ∈ L, A ∩ B ∈ L) :
    (LinearPathTuran.Exact.rank L = k → ∀ A : Finset (Fin k), A ≠ univ → A ∈ L) ∧
    (LinearPathTuran.Exact.rank L = k - 1 → LinearPathTuran.Exact.IsType1 L →
        ∃ i : Fin k, ∀ A : Finset (Fin k), A ≠ univ → i ∈ A → A ∈ L) ∧
    (4 ≤ k → LinearPathTuran.Exact.rank L = k - 1 → ¬ LinearPathTuran.Exact.IsType1 L →
        ∃ i j : Fin k, i ≠ j ∧ {i} ∈ L ∧ {j} ∈ L) := by
  classical
  have hcardE : ∀ x : Fin k, #((univ : Finset (Fin k)).erase x) = k - 1 := by
    intro x; rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  have sub_erase : ∀ (A : Finset (Fin k)) (y : Fin k), y ∉ A → A ⊆ univ.erase y :=
    fun A y hy z hz => mem_erase.mpr ⟨fun h => hy (h ▸ hz), mem_univ z⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hr A hA
    apply mem_of_separated L hcap A hA
    intro y hy
    refine ⟨univ.erase y, ?_, sub_erase A y hy, by simp⟩
    obtain ⟨B, hBL, hB⟩ := covered_of_lt_rank L (univ.erase y) (by rw [hcardE]; omega)
    rw [← eq_erase_of_superset B (hproper B hBL) y hB]; exact hBL
  · rintro - ⟨x, -, hx⟩
    refine ⟨x, fun A hA hxA => mem_of_separated L hcap A hA fun y hy => ?_⟩
    exact ⟨univ.erase y, hx y (fun h => hy (h ▸ hxA)), sub_erase A y hy, by simp⟩
  · intro hk4 hr hT
    set X := (univ : Finset (Fin k)).filter (fun x => univ.erase x ∉ L) with hXdef
    have hmemX : ∀ x, x ∈ X ↔ univ.erase x ∉ L := fun x => by simp [hXdef]
    -- some `univ.erase x` is missing, else the rank would be at least `k`
    have hXne : X.Nonempty := by
      by_contra hX
      rw [Finset.not_nonempty_iff_eq_empty] at hX
      have hall : ∀ x, univ.erase x ∈ L := fun x => by
        by_contra h; have := (hmemX x).mpr h; rw [hX] at this; simp at this
      obtain ⟨D, hDc, hD⟩ := Nat.sInf_mem (s := {d | ∃ D : Finset (Fin k), #D = d ∧
          ∀ B ∈ L, ¬ D ⊆ B}) ⟨k, univ, by simp, fun B hB h => hproper B hB
            (eq_univ_of_forall fun z => h (mem_univ z))⟩
      have hr' : #D = k - 1 := by rw [hDc]; exact hr
      have hDne : D ≠ univ := by
        intro h; rw [h, card_univ, Fintype.card_fin] at hr'; omega
      obtain ⟨y, hy⟩ : ∃ y, y ∉ D := by
        by_contra h; push Not at h; exact hDne (eq_univ_of_forall h)
      exact hD _ (hall y) (sub_erase D y hy)
    have hX2 : 2 ≤ #X := by
      by_contra h
      obtain ⟨x, hx⟩ := hXne
      apply hT
      refine ⟨x, (hmemX x).mp hx, fun y hyx => ?_⟩
      by_contra hy
      have hyX := (hmemX y).mpr hy
      have : 1 < #X := Finset.one_lt_card.mpr ⟨x, hx, y, hyX, fun h => hyx h.symm⟩
      omega
    -- `univ \ {a, b}` lies in `L` for distinct `a, b ∈ X`
    have hpair : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∃ B ∈ L, (univ \ {a, b}) ⊆ B ∧ a ∉ B := by
      intro a ha b hb hab
      have hc : #(univ \ ({a, b} : Finset (Fin k))) < LinearPathTuran.Exact.rank L := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          card_pair hab, hr]; omega
      obtain ⟨B, hBL, hB⟩ := covered_of_lt_rank L _ hc
      refine ⟨B, hBL, hB, fun haB => ?_⟩
      have hsub : univ.erase b ⊆ B := by
        intro z hz
        by_cases hza : z = a
        · exact hza ▸ haB
        · exact hB (by simp [hza, (mem_erase.mp hz).1])
      have := eq_erase_of_superset B (hproper B hBL) b hsub
      exact (hmemX b).mp hb (this ▸ hBL)
    have hsing : ∀ i : Fin k, 2 ≤ #(X.erase i) → ({i} : Finset (Fin k)) ∈ L := by
      intro i hi
      have hne : ({i} : Finset (Fin k)) ≠ univ := by
        intro h
        have := congrArg Finset.card h
        rw [card_singleton, card_univ, Fintype.card_fin] at this; omega
      apply mem_of_separated L hcap _ hne
      intro y hy
      have hyi : y ≠ i := fun h => hy (h ▸ mem_singleton_self y)
      by_cases hyX : y ∈ X
      · obtain ⟨b, hb, hby⟩ : ∃ b ∈ X.erase i, b ≠ y := by
          have : 1 < #(X.erase i) := by omega
          obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp this
          by_cases hby : b = y
          · exact ⟨c, hc, fun h => hbc (hby.trans h.symm)⟩
          · exact ⟨b, hb, hby⟩
        obtain ⟨B, hBL, hB, hyB⟩ := hpair y hyX b (mem_of_mem_erase hb) (Ne.symm hby)
        refine ⟨B, hBL, ?_, hyB⟩
        rw [singleton_subset_iff]
        apply hB
        simp [Ne.symm hyi, (ne_of_mem_erase hb).symm]
      · refine ⟨univ.erase y, by_contra fun h => hyX ((hmemX y).mpr h), ?_, by simp⟩
        exact sub_erase _ y hy
    by_cases h3 : 3 ≤ #X
    · have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
      have hgood : ∀ i, 2 ≤ #(X.erase i) := fun i => by
        have := Finset.pred_card_le_card_erase (s := X) (a := i); omega
      exact ⟨_, _, h01, hsing _ (hgood _), hsing _ (hgood _)⟩
    · have hXc : 1 < #Xᶜ := by
        rw [card_compl, Fintype.card_fin]; omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hXc
      have hgood : ∀ i, i ∈ Xᶜ → 2 ≤ #(X.erase i) := fun i hi => by
        rw [erase_eq_of_notMem (mem_compl.mp hi)]; omega
      exact ⟨i, j, hij, hsing i (hgood i hi), hsing j (hgood j hj)⟩
