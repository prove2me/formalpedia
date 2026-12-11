-- Prove2me | solution 1 for Casey2026.prop2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:29:17.671138+00:00
-- url     : https://prove2.me/submissions/a34ce6da-e426-4487-81c4-748abc75587d

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

set_option autoImplicit false

open Casey2026

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {W : Finset C} {cp : C} (hk : 1 ≤ E.k)
    (hW : W.card = E.k) (hcp : cp ∉ W) :
    ∃ cm ∈ W, PAV E W +
        (((E.k : ℚ) + 1) * (PAV E (insert cp W) - PAV E W) - Fintype.card V) / E.k
      ≤ PAV E ((insert cp W).erase cm) := by
  classical
  have hkpos : (0 : ℚ) < (E.k : ℚ) := by exact_mod_cast hk
  have hkne : (E.k : ℚ) ≠ 0 := ne_of_gt hkpos
  have hWcardq : (W.card : ℚ) = (E.k : ℚ) := by exact_mod_cast hW
  -- auxiliary: `s * (H s - H (s-1)) ≤ 1`
  have haux : ∀ m : ℕ, (m : ℚ) * (harmonic m - harmonic (m - 1)) ≤ 1 := by
    intro m
    cases m with
    | zero => simp
    | succ t =>
      have ht1 : ((t : ℚ) + 1) ≠ 0 := ne_of_gt (by positivity)
      rw [Nat.add_sub_cancel, harmonic_succ]
      simp only [add_sub_cancel_left]
      push_cast
      rw [mul_inv_cancel₀ ht1]
  -- per-voter inequality
  have hper : ∀ i : V, (E.k : ℚ) * harmonic (sat E W i) +
        ((E.k : ℚ) + 1) * (harmonic (sat E (insert cp W) i) - harmonic (sat E W i)) - 1 ≤
      ∑ cm ∈ W, harmonic (sat E ((insert cp W).erase cm) i) := by
    intro i
    set s := sat E W i with hsdef
    set A := E.approves i with hAdef
    have hsA : s = (A ∩ W).card := rfl
    have hs1ne : ((s : ℚ) + 1) ≠ 0 := ne_of_gt (by positivity)
    have hWfi : (W.filter (fun cm => cm ∈ A)).card = s := by
      have hset : W.filter (fun cm => cm ∈ A) = A ∩ W := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter]
        tauto
      rw [hset, ← hsA]
    have hsatI : sat E (insert cp W) i = if cp ∈ A then s + 1 else s := by
      have hset : A ∩ insert cp W = if cp ∈ A then insert cp (A ∩ W) else A ∩ W := by
        ext x
        by_cases h1 : cp ∈ A
        · rcases eq_or_ne x cp with rfl | hne
          · simp [h1, Finset.mem_inter, Finset.mem_insert]
          · simp [h1, hne, Finset.mem_inter, Finset.mem_insert]
        · rcases eq_or_ne x cp with rfl | hne
          · simp [h1, Finset.mem_inter, Finset.mem_insert]
          · simp [h1, hne, Finset.mem_inter, Finset.mem_insert]
      show (A ∩ insert cp W).card = _
      rw [hset]
      split_ifs with h1
      · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_inter, hcp]), ← hsA]
      · rw [← hsA]
    have hsatCm : ∀ cm ∈ W, sat E ((insert cp W).erase cm) i =
        if cm ∈ A then sat E (insert cp W) i - 1 else sat E (insert cp W) i := by
      intro cm hcm
      have hset : A ∩ (insert cp W).erase cm =
          if cm ∈ A then (A ∩ insert cp W).erase cm else A ∩ insert cp W := by
        ext x
        by_cases h1 : cm ∈ A
        · rcases eq_or_ne x cm with rfl | hne
          · simp [h1, Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
          · simp [h1, hne, Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
        · rcases eq_or_ne x cm with rfl | hne
          · simp [h1, Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
          · simp [h1, hne, Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
      show (A ∩ (insert cp W).erase cm).card = _
      rw [hset]
      split_ifs with h1
      · have hmem : cm ∈ A ∩ insert cp W := by
          simp [Finset.mem_inter, Finset.mem_insert, h1, hcm]
        show ((A ∩ insert cp W).erase cm).card = (A ∩ insert cp W).card - 1
        exact Finset.card_erase_of_mem hmem
      · rfl
    by_cases hcpA : cp ∈ A
    · -- cp approved by i: gain `1/(s+1)`, losses sum to `s/(s+1)`
      have hg : harmonic (s + 1) = harmonic s + ((s : ℚ) + 1)⁻¹ := by
        simp [harmonic_succ]
      have hterm : ∀ cm ∈ W, harmonic (sat E ((insert cp W).erase cm) i) =
          harmonic (s + 1) + (if cm ∈ A then (harmonic s - harmonic (s + 1)) else 0) := by
        intro cm hcm
        rw [hsatCm cm hcm, hsatI]
        simp only [hcpA, if_true]
        split_ifs with hcmA <;> simp <;> ring
      have hsumEq := Finset.sum_congr rfl hterm
      rw [hsumEq, Finset.sum_add_distrib]
      have h1 : ∑ _cm ∈ W, harmonic (s + 1) = (E.k : ℚ) * harmonic (s + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hWcardq]
      have h2 : ∑ cm ∈ W, (if cm ∈ A then (harmonic s - harmonic (s + 1)) else 0) =
          (s : ℚ) * (harmonic s - harmonic (s + 1)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hWfi]
      rw [h1, h2, hsatI]
      simp only [hcpA, if_true, hg]
      have heq : (E.k : ℚ) * (harmonic s + ((s : ℚ) + 1)⁻¹) +
            (s : ℚ) * (harmonic s - (harmonic s + ((s : ℚ) + 1)⁻¹)) =
          (E.k : ℚ) * harmonic s + ((E.k : ℚ) + 1) * ((s : ℚ) + 1)⁻¹ - 1 := by
        field_simp
        ring
      rw [heq]
      have hss : harmonic s + ((s : ℚ) + 1)⁻¹ - harmonic s = ((s : ℚ) + 1)⁻¹ := by ring
      rw [hss]
    · -- cp not approved by i: gain `0`, losses sum to `≤ 1`
      have hterm : ∀ cm ∈ W, harmonic (sat E ((insert cp W).erase cm) i) =
          harmonic s + (if cm ∈ A then (harmonic (s - 1) - harmonic s) else 0) := by
        intro cm hcm
        rw [hsatCm cm hcm, hsatI]
        simp only [hcpA, if_false]
        split_ifs with hcmA <;> simp <;> ring
      have hsumEq := Finset.sum_congr rfl hterm
      rw [hsumEq, Finset.sum_add_distrib]
      have h1 : ∑ _cm ∈ W, harmonic s = (E.k : ℚ) * harmonic s := by
        rw [Finset.sum_const, nsmul_eq_mul, hWcardq]
      have h2 : ∑ cm ∈ W, (if cm ∈ A then (harmonic (s - 1) - harmonic s) else 0) =
          (s : ℚ) * (harmonic (s - 1) - harmonic s) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hWfi]
      rw [h1, h2, hsatI]
      simp only [hcpA, if_false, sub_self, mul_zero, add_zero]
      have hnegsum : (s : ℚ) * (harmonic (s - 1) - harmonic s) =
          -((s : ℚ) * (harmonic s - harmonic (s - 1))) := by ring
      rw [hnegsum]
      have hle := haux s
      linarith
  -- sum over voters, swapping the order of summation
  have hswap : ∑ cm ∈ W, PAV E ((insert cp W).erase cm) =
      ∑ i, ∑ cm ∈ W, harmonic (sat E ((insert cp W).erase cm) i) := by
    simp only [PAV]
    rw [Finset.sum_comm]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hper i)
  have heq : ∑ i, ((E.k : ℚ) * harmonic (sat E W i) +
        ((E.k : ℚ) + 1) * (harmonic (sat E (insert cp W) i) - harmonic (sat E W i)) - 1) =
      (E.k : ℚ) * PAV E W + ((E.k : ℚ) + 1) * (PAV E (insert cp W) - PAV E W) -
        (Fintype.card V : ℚ) := by
    have hh1 : ∑ i, (E.k : ℚ) * harmonic (sat E W i) = (E.k : ℚ) * PAV E W := by
      simp only [PAV]
      rw [Finset.mul_sum]
    have hh2 : ∑ i, ((E.k : ℚ) + 1) * (harmonic (sat E (insert cp W) i) - harmonic (sat E W i)) =
        ((E.k : ℚ) + 1) * (PAV E (insert cp W) - PAV E W) := by
      simp only [PAV]
      rw [← Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hh3 : ∑ _i : V, (1 : ℚ) = (Fintype.card V : ℚ) := by simp
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hh1, hh2, hh3]
  rw [heq, ← hswap] at hsum
  -- averaging: some `cm` attains at least the average
  by_contra hcon
  push Not at hcon
  have hWne : W.Nonempty := by
    rw [← Finset.card_pos, hW]
    omega
  have hlt : ∑ cm ∈ W, PAV E ((insert cp W).erase cm) <
      ∑ _cm ∈ W, (PAV E W + (((E.k : ℚ) + 1) * (PAV E (insert cp W) - PAV E W) -
        (Fintype.card V : ℚ)) / (E.k : ℚ)) :=
    Finset.sum_lt_sum_of_nonempty hWne (fun cm hcm => hcon cm hcm)
  have hR : ∑ _cm ∈ W, (PAV E W + (((E.k : ℚ) + 1) * (PAV E (insert cp W) - PAV E W) -
        (Fintype.card V : ℚ)) / (E.k : ℚ)) =
      (E.k : ℚ) * PAV E W + ((E.k : ℚ) + 1) * (PAV E (insert cp W) - PAV E W) -
        (Fintype.card V : ℚ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hWcardq]
    field_simp
    ring
  rw [hR] at hlt
  linarith
