-- Prove2me | solution 1 for AirrOpenFranklFrontier.frankl_pair_case
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T09:06:48.722755+00:00
-- url     : https://prove2.me/submissions/c507aa14-98ee-4019-b594-3b01a8555e05

import Definitions.hex_ac.hex_e8.Def_AirrOpenFranklFrontier
import Mathlib

open AirrOpenFranklFrontier
theorem solution {n : Nat} (F : UCFamily n) (i j : Fin n)
    (hpair : ∃ P ∈ F.sets, isPairSet i j P) :
    F.sets.length ≤ 2 * freq F i ∨ F.sets.length ≤ 2 * freq F j := by
  classical
  obtain ⟨P, hPF, hij, hPi, hPj, hPk⟩ := hpair
  have hlen : F.sets.length = F.sets.toFinset.card := (List.toFinset_card_of_nodup F.nodup).symm
  have hfreq : ∀ k, freq F k = (F.sets.toFinset.filter fun A => A k = true).card := by
    intro k
    unfold freq
    rw [← List.toFinset_card_of_nodup (F.nodup.filter _), List.toFinset_filter]
  have hinj : (F.sets.toFinset.filter fun A => A i = false ∧ A j = false).card ≤
      (F.sets.toFinset.filter fun A => A i = true ∧ A j = true).card := by
    apply Finset.card_le_card_of_injOn (fun A => subsetUnion A P)
    · intro A hA
      simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hA ⊢
      exact ⟨F.union_closed A hA.1 P hPF, by simp [subsetUnion, hPi], by simp [subsetUnion, hPj]⟩
    · intro A hA B hB hAB
      simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hA hB
      funext k
      have := congrFun hAB k
      by_cases hki : k = i
      · subst hki; rw [hA.2.1, hB.2.1]
      by_cases hkj : k = j
      · subst hkj; rw [hA.2.2, hB.2.2]
      simpa [subsetUnion, hPk k hki hkj] using this
  have hsum : (F.sets.toFinset.filter fun A => A i = true).card
      + (F.sets.toFinset.filter fun A => A j = true).card
      + (F.sets.toFinset.filter fun A => A i = false ∧ A j = false).card
      = F.sets.toFinset.card + (F.sets.toFinset.filter fun A => A i = true ∧ A j = true).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      Finset.card_eq_sum_ones F.sets.toFinset, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    cases A i <;> cases A j <;> simp
  rw [hlen, hfreq i, hfreq j]
  omega
