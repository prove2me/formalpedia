-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.totient_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:42:34.250455+00:00
-- url     : https://prove2.me/submissions/e041695d-c413-409c-99c8-1a4594922fea

import Mathlib
import Definitions.hex_46.hex_92.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigCover
import Theorems.hex_3a.hex_fc.Thm_DiscreteGroups_sglob_DzDig_cover_bound
import Theorems.hex_9e.hex_9f.Thm_DiscreteGroups_sglob_DzDig_diff_mod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset
namespace DiscreteGroups.sglob.DzDig
theorem _root_.solution {N e n k k' p : ℕ} (hN : 0 < N) (he : 0 < e)
    (hno : ∀ j < n, ¬ k' ≡ k * p ^ j [MOD N])
    (hm : ∀ u < N, N.Coprime u → ∃ j < n, p ^ j * (u * k % N) % N / e = u * k' % N / e) :
    N.totient ≤ n * (2 * (e - 1)) := by
  have hsub : (range N).filter (fun a => N.Coprime a) ⊆ (range n).biUnion (fun j =>
      (range N).filter (fun u => 0 < u * (k' % N + (N - k * p ^ j % N)) % N
          ∧ u * (k' % N + (N - k * p ^ j % N)) % N < e)
      ∪ (range N).filter (fun u => 0 < u * (k * p ^ j % N + (N - k' % N)) % N
          ∧ u * (k * p ^ j % N + (N - k' % N)) % N < e)) := by
    intro u hu
    rw [mem_filter, mem_range] at hu
    obtain ⟨j, hj, hje⟩ := hm u hu.1 hu.2
    rw [mem_biUnion]
    refine ⟨j, mem_range.mpr hj, ?_⟩
    have hy : p ^ j * (u * k % N) % N = u * (k * p ^ j) % N := by
      rw [Nat.mul_mod_mod, show p ^ j * (u * k) = u * (k * p ^ j) by ring]
    rw [hy] at hje
    have hb1 := Nat.div_add_mod (u * k' % N) e
    have hb2 := Nat.div_add_mod (u * (k * p ^ j) % N) e
    have hm1 := Nat.mod_lt (u * k' % N) he
    have hm2 := Nat.mod_lt (u * (k * p ^ j) % N) he
    rw [hje] at hb2
    rw [mem_union, mem_filter, mem_filter, mem_range]
    rcases lt_trichotomy (u * (k * p ^ j) % N) (u * k' % N) with h | h | h
    · left
      rw [diff_mod hN h.le]
      exact ⟨hu.1, by omega, by omega⟩
    · exfalso
      apply hno j hj
      have h' : u * k' ≡ u * (k * p ^ j) [MOD N] := h.symm
      exact Nat.ModEq.cancel_left_of_coprime hu.2 h'
    · right
      rw [diff_mod hN h.le]
      exact ⟨hu.1, by omega, by omega⟩
  calc N.totient = #((range N).filter (fun a => N.Coprime a)) := Nat.totient_eq_card_coprime N
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ j ∈ range n, 2 * (e - 1) := by
        apply sum_le_sum
        intro j _
        calc _ ≤ _ := card_union_le _ _
          _ ≤ (e - 1) + (e - 1) := add_le_add (cover_bound _ _ _) (cover_bound _ _ _)
          _ = 2 * (e - 1) := by ring
    _ = n * (2 * (e - 1)) := by rw [sum_const, card_range, smul_eq_mul]
end DiscreteGroups.sglob.DzDig
