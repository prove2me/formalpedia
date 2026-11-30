-- Prove2me | solution 1 for SeymourMFMC.Binary.zblock_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:23:02.632741+00:00
-- url     : https://prove2.me/submissions/a6988b34-fe80-4310-9f81-1e89212882d5

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit
import Theorems.hex_2c.hex_7a.Thm_SeymourMFMC_Binary_claim_5_10
import Theorems.hex_88.hex_76.Thm_SeymourMFMC_Binary_claim_5_12
import Theorems.hex_d1.hex_11.Thm_SeymourMFMC_Binary_claim_5_14

namespace SeymourMFMC.Binary

private lemma zbs_arrow_congr {α : Type*} [DecidableEq α] {L : Finset (Finset α)}
    (hL : IsClutter L) (hbin : IsBinary L) {a b a' b' : α} (hab : Arrow L a b)
    (ha' : a' ∈ point L a) (hb' : b' ∈ point L b) : Arrow L a' b' := by
  have haG := hab.1
  have hbG := hab.2.1
  have ha'' := (mem_point_iff hL hbin haG).mp ha'
  have hb'' := (mem_point_iff hL hbin hbG).mp hb'
  refine ⟨ha''.1, hb''.1, fun B hB ha'B => ?_, fun h => ?_⟩
  · have hBb := (mem_mb.mp hB).1
    have haB := (ha''.2 B hBb).mpr ha'B
    exact (hb''.2 B hBb).mp (hab.2.2.1 B hB haB)
  · have e1 : point L a' = point L a := point_eq_of_mem hL hbin haG ha'
    rw [e1] at h
    have e2 : point L b' = point L a := point_eq_of_mem hL hbin haG h
    have e3 : point L b' = point L b := point_eq_of_mem hL hbin hbG hb'
    apply hab.2.2.2
    rw [← e2, e3]
    exact mem_point_self L b

private lemma zbs_filter {α : Type*} [DecidableEq α] {L : Finset (Finset α)} (hL : MinCE L)
    {y z : α} (hz : z ∈ Zset L) (hyz : Arrow L y z) :
    (ground L).filter (fun y' => Arrow L y' z) = point L y := by
  ext y'
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩
    exact claim_5_14 L hL z y' y hz h hyz
  · intro h
    have h' : Arrow L y' z := zbs_arrow_congr hL.clutter hL.binary hyz h (mem_point_self L z)
    exact ⟨h'.1, h'⟩

private lemma zbs_zset_closed {α : Type*} [DecidableEq α] {L : Finset (Finset α)}
    (hL : MinCE L) {z z' : α} (hz : z ∈ Zset L) (hz' : z' ∈ point L z) : z' ∈ Zset L := by
  have hcl := hL.clutter
  have hbin := hL.binary
  have hzG : z ∈ ground L := (Finset.mem_filter.mp hz).1
  have hz'G : z' ∈ ground L := point_subset_ground hzG hz'
  have hzz' : z ∈ point L z' := mem_point_comm hcl hbin hzG hz'
  refine Finset.mem_filter.mpr ⟨hz'G, fun x hx hxz' => ?_⟩
  have hxz : Arrow L x z := zbs_arrow_congr hcl hbin hxz' (mem_point_self L x) hzz'
  have hzx : Arrow L z x := (Finset.mem_filter.mp hz).2 x hx hxz
  exact zbs_arrow_congr hcl hbin hzx hz' (mem_point_self L x)

private lemma zbs_congr {α : Type*} [DecidableEq α] {L : Finset (Finset α)} (hL : MinCE L)
    {z z' : α} (hzG : z ∈ ground L) (hz' : z' ∈ point L z) : Zblock L z' = Zblock L z := by
  have hcl := hL.clutter
  have hbin := hL.binary
  have hzz' : z ∈ point L z' := mem_point_comm hcl hbin hzG hz'
  unfold Zblock
  rw [point_eq_of_mem hcl hbin hzG hz']
  congr 1
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, zbs_arrow_congr hcl hbin h2 (mem_point_self L y) hzz'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, zbs_arrow_congr hcl hbin h2 (mem_point_self L y) hz'⟩

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (z : α) (hz : z ∈ Zset L) :
    (∃ y ∈ Zset L, Arrow L y z ∧ Arrow L z y ∧ Zblock L z = point L z ∪ point L y ∧
        Disjoint (point L z) (point L y) ∧ Zblock L y = Zblock L z) ∧
      Zblock L z ⊆ Zset L ∧
      (∀ z' ∈ Zblock L z, Zblock L z' = Zblock L z) ∧
      (∀ z' ∈ Zset L, (Arrow L z' z ↔ z' ∈ Zblock L z ∧ z' ∉ point L z)) ∧
      (∀ B ∈ mb L, (B ∩ Zblock L z).Nonempty → Zblock L z ⊆ B) := by
  have hcl := hL.clutter
  have hbin := hL.binary
  have hzG : z ∈ ground L := (Finset.mem_filter.mp hz).1
  -- a predecessor of z
  have hni := claim_5_10 L hL z hzG
  obtain ⟨y, hyG, hyz⟩ : ∃ y ∈ ground L, Arrow L y z := by
    by_contra hcon
    push Not at hcon
    exact hni ⟨hzG, fun x hx h => hcon x hx h⟩
  have hy : y ∈ Zset L := claim_5_12 L hL z y hz hyz
  have hzy : Arrow L z y := (Finset.mem_filter.mp hz).2 y hyG hyz
  have hblk : Zblock L z = point L z ∪ point L y := by
    unfold Zblock; rw [zbs_filter hL hz hyz]
  have hblky : Zblock L y = point L y ∪ point L z := by
    unfold Zblock; rw [zbs_filter hL hy hzy]
  have hdisj : Disjoint (point L z) (point L y) := by
    rw [Finset.disjoint_left]
    intro v hvz hvy
    have e1 := point_eq_of_mem hcl hbin hzG hvz
    have e2 := point_eq_of_mem hcl hbin hyG hvy
    apply hyz.2.2.2
    rw [← e2, e1]
    exact mem_point_self L z
  have hyy : Zblock L y = Zblock L z := by rw [hblk, hblky, Finset.union_comm]
  refine ⟨⟨y, hy, hyz, hzy, hblk, hdisj, hyy⟩, ?_, ?_, ?_, ?_⟩
  · rw [hblk]
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact zbs_zset_closed hL hz hv
    · exact zbs_zset_closed hL hy hv
  · intro z' hz'
    rw [hblk] at hz'
    rcases Finset.mem_union.mp hz' with hv | hv
    · exact zbs_congr hL hzG hv
    · rw [zbs_congr hL hyG hv, hyy]
  · intro z' hz'
    constructor
    · intro h
      refine ⟨?_, fun hp => h.2.2.2 (mem_point_comm hcl hbin hzG hp)⟩
      unfold Zblock
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h.1, h⟩)
    · rintro ⟨h1, h2⟩
      rw [hblk] at h1
      rcases Finset.mem_union.mp h1 with hv | hv
      · exact absurd hv h2
      · exact zbs_arrow_congr hcl hbin hyz hv (mem_point_self L z)
  · intro B hB hne
    have hBb := (mem_mb.mp hB).1
    obtain ⟨v, hv⟩ := hne
    rw [Finset.mem_inter] at hv
    rw [hblk] at hv ⊢
    rcases Finset.mem_union.mp hv.2 with hvz | hvy
    · have hPz : point L z ⊆ B := by
        rw [← point_eq_of_mem hcl hbin hzG hvz]
        exact point_subset_of_mem_blocker hcl hbin hBb hv.1
      have hyB : y ∈ B := hzy.2.2.1 B hB (hPz (mem_point_self L z))
      exact Finset.union_subset hPz (point_subset_of_mem_blocker hcl hbin hBb hyB)
    · have hPy : point L y ⊆ B := by
        rw [← point_eq_of_mem hcl hbin hyG hvy]
        exact point_subset_of_mem_blocker hcl hbin hBb hv.1
      have hzB : z ∈ B := hyz.2.2.1 B hB (hPy (mem_point_self L y))
      exact Finset.union_subset (point_subset_of_mem_blocker hcl hbin hBb hzB) hPy

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (z : α) (hz : z ∈ Zset L) :
    (∃ y ∈ Zset L, Arrow L y z ∧ Arrow L z y ∧ Zblock L z = point L z ∪ point L y ∧
        Disjoint (point L z) (point L y) ∧ Zblock L y = Zblock L z) ∧
      Zblock L z ⊆ Zset L ∧
      (∀ z' ∈ Zblock L z, Zblock L z' = Zblock L z) ∧
      (∀ z' ∈ Zset L, (Arrow L z' z ↔ z' ∈ Zblock L z ∧ z' ∉ point L z)) ∧
      (∀ B ∈ mb L, (B ∩ Zblock L z).Nonempty → Zblock L z ⊆ B) := by
  exact SeymourMFMC.Binary.solution_inner L hL z hz
