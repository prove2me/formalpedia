-- Prove2me | solution 1 for Prove2MeAlmironMoyanoWilfThreshold.uniform_threshold
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T15:40:28.154415+00:00
-- url     : https://prove2.me/submissions/729f6cb6-2533-48a0-b2a0-e6dc6d335ada

import Mathlib
import Definitions.hex_84.hex_70.Def_Prove2MeAlmironMoyanoWilfThreshold

open Prove2MeAlmironMoyanoWilfThreshold

lemma amwt_mult (S : Set ℕ) (hS : Prove2MeAlmironMoyanoWilfThreshold.Semigroup S) :
    0 < multiplicity S ∧ multiplicity S ∈ S ∧ ∀ s ∈ S, s = 0 ∨ multiplicity S ≤ s := by
  obtain ⟨_, _, c, hc⟩ := hS
  have hne : ({m | 0 < m ∧ m ∈ S} : Set ℕ).Nonempty := ⟨c+1, by omega, hc _ (by omega)⟩
  have h := Nat.sInf_mem hne
  refine ⟨h.1, h.2, fun s hs => ?_⟩
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (Nat.sInf_le ⟨h0, hs⟩)

lemma amwt_tail (D : Set ℕ) (c0 : ℕ) (h : Tail D c0) : Tail D (conductor D) :=
  Nat.sInf_mem (s := {c | Tail D c}) ⟨c0, h⟩

theorem solution (S : Set ℕ) (hS : Prove2MeAlmironMoyanoWilfThreshold.Semigroup S) :
    IsLeast {k | 0 < k ∧ ∀ D : Set ℕ, ModuleFor S D → 0 ≤ wilfValue D k} (multiplicity S) := by
  obtain ⟨hm0, hmS, hmin⟩ := amwt_mult S hS
  set m := multiplicity S with hmdef
  refine ⟨⟨hm0, fun D hD => ?_⟩, fun k hk => ?_⟩
  · obtain ⟨h0, hcl⟩ := hD
    obtain ⟨_, _, c0, hc0⟩ := hS
    have hT : Tail D c0 := fun n hn => by simpa using hcl 0 h0 n (hc0 n hn)
    obtain ⟨c, hcdef⟩ : ∃ c, conductor D = c := ⟨_, rfl⟩
    have hmul : ∀ j : ℕ, j * m ∈ D := by
      intro j
      induction j with
      | zero => simpa using h0
      | succ j ih => simpa [Nat.succ_mul] using hcl _ ih m hmS
    unfold wilfValue leftCount
    rw [hcdef]
    rcases Nat.eq_zero_or_pos c with hc | hc
    · rw [hc]; simp
    have hsub : ((Finset.range ((c-1)/m+1)).image (fun j => j*m) : Set ℕ) ⊆ D ∩ Set.Iio c := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      refine ⟨hmul j, ?_⟩
      have : j ≤ (c-1)/m := by omega
      have := (Nat.le_div_iff_mul_le hm0).1 this
      show j*m < c
      omega
    have hfin : (D ∩ Set.Iio c).Finite := (Set.finite_Iio c).subset Set.inter_subset_right
    have hcard := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun a b h => by
      simpa [hm0.ne'] using h), Finset.card_range] at hcard
    have h2 : c - 1 < m * ((c-1)/m + 1) := by
      have := Nat.lt_mul_div_succ (c-1) hm0
      linarith
    have h3 : (c : ℤ) ≤ m * (D ∩ Set.Iio c).ncard := by
      have : c ≤ m * (D ∩ Set.Iio c).ncard :=
        le_trans (by omega) (Nat.mul_le_mul_left m hcard)
      exact_mod_cast this
    show (0:ℤ) ≤ (m:ℤ) * ((D ∩ Set.Iio c).ncard : ℤ) - c
    linarith
  · obtain ⟨hk0, hkD⟩ := hk
    by_contra hlt
    push Not at hlt
    set D : Set ℕ := {x | x = 0 ∨ m ≤ x} with hD
    have hmod : ModuleFor S D := by
      refine ⟨Or.inl rfl, fun d hd s hs => ?_⟩
      rcases hmin s hs with h | h <;> rcases hd with h' | h' <;>
        first | (left; omega) | (right; omega)
    have hcond : conductor D = m := by
      apply le_antisymm
      · exact Nat.sInf_le (fun n hn => Or.inr hn)
      · apply le_csInf ⟨m, show Tail D m from fun n hn => Or.inr hn⟩
        intro c hc
        by_contra hcm
        have := hc (m-1) (by omega)
        rcases this with h | h <;> omega
    have hleft : leftCount D = 1 := by
      unfold leftCount
      rw [hcond]
      have : D ∩ Set.Iio m = {0} := by
        ext x; simp only [hD, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio,
          Set.mem_singleton_iff]; omega
      rw [this, Set.ncard_singleton]
    have := hkD D hmod
    unfold wilfValue at this
    rw [hleft, hcond] at this
    push_cast at this
    omega
