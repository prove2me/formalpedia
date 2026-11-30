-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:34:57.07854+00:00
-- url     : https://prove2.me/submissions/14edebd4-0ff1-498e-9b65-3c910ab3f5d4

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit
import Theorems.hex_88.hex_76.Thm_SeymourMFMC_Binary_claim_5_12
import Theorems.hex_b3.hex_d4.Thm_SeymourMFMC_Binary_claim_5_13

namespace SeymourMFMC.Binary

private lemma c514_pair {α : Type*} [DecidableEq α] {y z : α} (hyz : y ≠ z) (B : Finset α) :
    (B \ {y, z}).card + (if y ∈ B then 1 else 0) + (if z ∈ B then 1 else 0) = B.card := by
  have h := Finset.card_sdiff_add_card_inter B {y, z}
  have hi : (B ∩ {y, z}).card = (if y ∈ B then 1 else 0) + (if z ∈ B then 1 else 0) := by
    by_cases hy : y ∈ B <;> by_cases hz : z ∈ B
    · have : B ∩ {y, z} = {y, z} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl) <;> simp_all
      rw [this, Finset.card_pair hyz]; simp [hy, hz]
    · have : B ∩ {y, z} = {y} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩
          · rfl
          · exact absurd h1 hz
        · rintro rfl; exact ⟨hy, Or.inl rfl⟩
      rw [this]; simp [hy, hz]
    · have : B ∩ {y, z} = {z} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩
          · exact absurd h1 hy
          · rfl
        · rintro rfl; exact ⟨hz, Or.inr rfl⟩
      rw [this]; simp [hy, hz]
    · have : B ∩ {y, z} = ∅ := by
        ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl | rfl⟩
        · exact hy h1
        · exact hz h1
      rw [this]; simp [hy, hz]
  omega

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (z y₁ y₂ : α) (hz : z ∈ Zset L) (h₁ : Arrow L y₁ z) (h₂ : Arrow L y₂ z) :
    y₁ ∈ point L y₂ := by
  have hy1 : y₁ ∈ Zset L := claim_5_12 L hL z y₁ hz h₁
  have hy2 : y₂ ∈ Zset L := claim_5_12 L hL z y₂ hz h₂
  have p1 := claim_5_13 L hL y₁ z hy1 hz h₁
  have p2 := claim_5_13 L hL y₂ z hy2 hz h₂
  have hne1 : y₁ ≠ z := fun h => by subst h; exact h₁.2.2.2 (mem_point_self L _)
  have hne2 : y₂ ≠ z := fun h => by subst h; exact h₂.2.2.2 (mem_point_self L _)
  have hG2 : y₂ ∈ ground L := h₂.1
  rw [mem_point_iff hL.clutter hL.binary hG2]
  refine ⟨h₁.1, fun B hB => ?_⟩
  have a1 := p1 B hB
  have a2 := p2 B hB
  have c1 := c514_pair hne1 B
  have c2 := c514_pair hne2 B
  by_cases hb1 : y₁ ∈ B <;> by_cases hb2 : y₂ ∈ B <;> by_cases hbz : z ∈ B <;>
    simp only [hb1, hb2, hbz, if_true, if_false] at c1 c2 <;> simp only [hb1, hb2] <;> omega

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (z y₁ y₂ : α) (hz : z ∈ Zset L) (h₁ : Arrow L y₁ z) (h₂ : Arrow L y₂ z) :
    y₁ ∈ point L y₂ := by
  exact SeymourMFMC.Binary.solution_inner L hL z y₁ y₂ hz h₁ h₂
