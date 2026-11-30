-- Prove2me | solution 1 for FoundationsML.MultiClass.delta_and_constant_class_vc_dimension_three
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:53:02.044589+00:00
-- url     : https://prove2.me/submissions/b8b3fcb4-52b5-4ad8-952e-cc412ad10cd2

import Mathlib
import Definitions.hex_a8.hex_bb.Def_FoundationsML_RademacherVC_HasVCDim

open FoundationsML.RademacherVC

theorem solution {X : Type*} [DecidableEq X] (p q r : X) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    HasVCDim ({fun _ => true, fun _ => false} ∪ Set.range (fun a : X => fun x => decide (x = a)) ∪
      Set.range (fun a : X => fun x => !decide (x = a))) 3 := by
  classical
  set H : Set (X → Bool) := {fun _ => true, fun _ => false} ∪
    Set.range (fun a : X => fun x => decide (x = a)) ∪
    Set.range (fun a : X => fun x => !decide (x = a)) with hH
  haveI : Nonempty X := ⟨p⟩
  have hbdd : ∀ m, BddAbove (Set.range fun x : Fin m → X =>
      Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ x}) := by
    intro m
    refine ⟨2 ^ m, ?_⟩
    rintro _ ⟨z, rfl⟩
    calc Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ z} ≤ Nat.card (Fin m → Bool) := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_subtype_le _
      _ = 2 ^ m := by simp
  -- upper bound on the number of traces
  have hcount : ∀ m (x : Fin m → X), Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ x} ≤ 2 + m + m := by
    intro m x
    let S : Finset (Fin m → Bool) := ({fun _ => true, fun _ => false} : Finset (Fin m → Bool)) ∪
      Finset.univ.image (fun j => fun i => decide (x i = x j)) ∪
      Finset.univ.image (fun j => fun i => !decide (x i = x j))
    have hsub : ∀ t, (∃ h ∈ H, t = h ∘ x) → t ∈ S := by
      rintro t ⟨h, hh, rfl⟩
      rcases hh with (hh | ⟨a, rfl⟩) | ⟨a, rfl⟩
      · rcases hh with rfl | rfl
        · simp [S]
        · simp [S]
      · by_cases hex : ∃ j, x j = a
        · obtain ⟨j, rfl⟩ := hex
          simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left; right; exact ⟨j, rfl⟩
        · push Not at hex
          simp only [S, Finset.mem_union]
          left; left
          have : ((fun x => decide (x = a)) ∘ x) = fun _ => false := by
            funext i; simp [hex i]
          rw [this]; simp
      · by_cases hex : ∃ j, x j = a
        · obtain ⟨j, rfl⟩ := hex
          simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          right; exact ⟨j, rfl⟩
        · push Not at hex
          simp only [S, Finset.mem_union]
          left; left
          have : ((fun x => !decide (x = a)) ∘ x) = fun _ => true := by
            funext i; simp [hex i]
          rw [this]; simp
    calc Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ x}
        ≤ Nat.card {t : Fin m → Bool // t ∈ S} :=
          Nat.card_mono (Set.toFinite _) (fun t ht => hsub t ht)
      _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp
      _ ≤ 2 + m + m := by
          refine (Finset.card_union_le _ _).trans ?_
          refine add_le_add ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) ?_
          · exact (Finset.card_insert_le _ _).trans (by simp)
          · exact Finset.card_image_le.trans (by simp)
          · exact Finset.card_image_le.trans (by simp)
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · unfold GrowthFunction
    refine ciSup_le fun z => ?_
    calc Nat.card {t : Fin 3 → Bool // ∃ h ∈ H, t = h ∘ z} ≤ Nat.card (Fin 3 → Bool) := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_subtype_le _
      _ = 2 ^ 3 := by simp
  · unfold GrowthFunction
    refine le_trans ?_ (le_ciSup (hbdd 3) ![p, q, r])
    have hall : ∀ t : Fin 3 → Bool, ∃ h ∈ H, t = h ∘ ![p, q, r] := by
      intro t
      have ht : t = ![t 0, t 1, t 2] := by funext i; fin_cases i <;> rfl
      rw [ht]
      generalize t 0 = a, t 1 = b, t 2 = c
      have hqp := hpq.symm; have hrp := hpr.symm; have hrq := hqr.symm
      cases a <;> cases b <;> cases c
      · exact ⟨fun _ => false, Or.inl (Or.inl (Or.inr rfl)), by
          funext i; fin_cases i <;> simp⟩
      · exact ⟨fun x => decide (x = r), Or.inl (Or.inr ⟨r, rfl⟩), by
          funext i; fin_cases i <;> simp [hpr, hqr]⟩
      · exact ⟨fun x => decide (x = q), Or.inl (Or.inr ⟨q, rfl⟩), by
          funext i; fin_cases i <;> simp [hpq, hrq]⟩
      · exact ⟨fun x => !decide (x = p), Or.inr ⟨p, rfl⟩, by
          funext i; fin_cases i <;> simp [hqp, hrp]⟩
      · exact ⟨fun x => decide (x = p), Or.inl (Or.inr ⟨p, rfl⟩), by
          funext i; fin_cases i <;> simp [hqp, hrp]⟩
      · exact ⟨fun x => !decide (x = q), Or.inr ⟨q, rfl⟩, by
          funext i; fin_cases i <;> simp [hpq, hrq]⟩
      · exact ⟨fun x => !decide (x = r), Or.inr ⟨r, rfl⟩, by
          funext i; fin_cases i <;> simp [hpr, hqr]⟩
      · exact ⟨fun _ => true, Or.inl (Or.inl (Or.inl rfl)), by
          funext i; fin_cases i <;> simp⟩
    have : Nat.card {t : Fin 3 → Bool // ∃ h ∈ H, t = h ∘ ![p, q, r]} = Nat.card (Fin 3 → Bool) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [hall]
    rw [this]; simp
  · intro m hm
    by_contra hlt
    push Not at hlt
    have h1 : GrowthFunction H m ≤ 2 + m + m := by
      unfold GrowthFunction
      exact ciSup_le fun z => hcount m z
    have h2 : ∀ n, 4 ≤ n → 2 + n + n < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => rw [pow_succ]; omega
    have h3 := h2 m (by omega)
    rw [hm] at h1
    omega
