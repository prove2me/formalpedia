-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:58:37.942061+00:00
-- url     : https://prove2.me/submissions/4f57197a-f8a3-4e70-9ee6-b23bb3ae2584

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Theorems.hex_2c.hex_7a.Thm_SeymourMFMC_Binary_claim_5_10

namespace SeymourMFMC.Binary

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (x : α) (hx : x ∈ ground L) (hxZ : x ∉ Zset L) :
    ∃ z ∈ Zset L, Arrow L z x := by
  have hc := hL.clutter
  have hb := hL.binary
  have hni := claim_5_10 L hL x hx
  have hS : ((ground L).filter (fun z => Arrow L z x)).Nonempty := by
    by_contra hne
    apply hni
    refine ⟨hx, fun y hy hyx => hne ⟨y, Finset.mem_filter.mpr ⟨hy, hyx⟩⟩⟩
  obtain ⟨z, hzS, hzmin⟩ := Finset.exists_min_image _
    (fun z => ((mb L).filter (fun B => z ∈ B)).card) hS
  rw [Finset.mem_filter] at hzS
  obtain ⟨hzG, hzx⟩ := hzS
  refine ⟨z, ?_, hzx⟩
  rw [Zset, Finset.mem_filter]
  refine ⟨hzG, fun y hyG hyz => ?_⟩
  obtain ⟨-, -, hyzB, hzpy⟩ := hyz
  have hypz : y ∉ point L z := fun h => hzpy (mem_point_comm hc hb hzG h)
  obtain ⟨-, -, hzxB, hxpz⟩ := hzx
  by_cases hypx : y ∈ point L x
  · refine ⟨hzG, hyG, fun B hB hzB => ?_, hypz⟩
    exact point_subset_of_mem_blocker hc hb (mem_mb.mp hB).1 (hzxB B hB hzB) hypx
  · have hyx : Arrow L y x := by
      refine ⟨hyG, hx, fun B hB hyB => hzxB B hB (hyzB B hB hyB), fun h => ?_⟩
      exact hypx (mem_point_comm hc hb hyG h)
    have hle := hzmin y (Finset.mem_filter.mpr ⟨hyG, hyx⟩)
    have hsub : (mb L).filter (fun B => y ∈ B) ⊆ (mb L).filter (fun B => z ∈ B) := by
      intro B hB
      rw [Finset.mem_filter] at hB ⊢
      exact ⟨hB.1, hyzB B hB.1 hB.2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    refine ⟨hzG, hyG, fun B hB hzB => ?_, hypz⟩
    have : B ∈ (mb L).filter (fun B => z ∈ B) := Finset.mem_filter.mpr ⟨hB, hzB⟩
    rw [← heq] at this
    exact (Finset.mem_filter.mp this).2

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (x : α) (hx : x ∈ ground L) (hxZ : x ∉ Zset L) :
    ∃ z ∈ Zset L, Arrow L z x := by
  exact SeymourMFMC.Binary.solution_inner L hL x hx hxZ
