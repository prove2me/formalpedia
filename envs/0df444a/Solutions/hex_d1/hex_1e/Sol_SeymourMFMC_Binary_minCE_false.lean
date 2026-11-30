-- Prove2me | solution 1 for SeymourMFMC.Binary.minCE_false
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:39:02.925441+00:00
-- url     : https://prove2.me/submissions/eeab316e-f139-464d-b483-f9656bbcdbb6

import Mathlib
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Theorems.hex_0b.hex_5b.Thm_SeymourMFMC_Binary_Q6_minor_of_configuration
import Theorems.hex_3f.hex_b7.Thm_SeymourMFMC_Binary_claim_5_15
import Theorems.hex_2d.hex_d9.Thm_SeymourMFMC_Binary_claim_5_16
import Theorems.hex_71.hex_79.Thm_SeymourMFMC_Binary_claim_5_17
import Theorems.hex_3d.hex_c3.Thm_SeymourMFMC_Binary_claim_5_18
import Theorems.hex_7a.hex_a6.Thm_SeymourMFMC_Binary_claim_5_19
import Theorems.hex_fb.hex_a8.Thm_SeymourMFMC_Binary_claim_5_23
import Theorems.hex_cc.hex_dd.Thm_SeymourMFMC_Binary_claim_5_24
import Theorems.hex_44.hex_b0.Thm_SeymourMFMC_Binary_claim_5_26
import Theorems.hex_c0.hex_1c.Thm_SeymourMFMC_Binary_claim_5_28
import Theorems.hex_52.hex_96.Thm_SeymourMFMC_Binary_claim_5_29
import Theorems.hex_f8.hex_94.Thm_SeymourMFMC_Binary_zblock_spec

-- ===== part A =====
namespace SeymourMFMC.Binary

variable {α : Type*} [DecidableEq α]

theorem eg_card_inter (S B : Finset α) :
    (S ∩ B).card = ∑ x ∈ S, if x ∈ B then 1 else 0 := by
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter]

theorem eg_isCycle_of_sum {L : Finset (Finset α)} {S : Finset α} (hS : S ⊆ ground L)
    (h : ∀ B ∈ blocker L, Even (∑ x ∈ S, if x ∈ B then 1 else 0)) : IsCycle L S :=
  ⟨hS, fun B hB => by rw [eg_card_inter]; exact h B hB⟩

theorem eg_sum_of_isCycle {L : Finset (Finset α)} {S : Finset α} (h : IsCycle L S)
    {B : Finset α} (hB : B ∈ blocker L) : Even (∑ x ∈ S, if x ∈ B then 1 else 0) := by
  rw [← eg_card_inter]; exact h.2 B hB

/-! ### Small cycles -/

theorem eg_singleton_not_cycle {L : Finset (Finset α)} (hL : IsClutter L) {x : α}
    (hx : x ∈ ground L) : ¬ IsCycle L {x} := by
  intro h
  obtain ⟨A, hA, hxA⟩ := mem_ground.mp hx
  obtain ⟨B, hB, hAB⟩ := exists_blocker_inter_eq_singleton hL hA hxA
  have hxB : x ∈ B := (Finset.mem_inter.mp (hAB ▸ Finset.mem_singleton_self x)).2
  have := eg_sum_of_isCycle h hB
  simp [hxB] at this

theorem eg_pair_cycle_mem_iff {L : Finset (Finset α)} {x y : α} (hxy : x ≠ y)
    (h : IsCycle L {x, y}) {B : Finset α} (hB : B ∈ blocker L) : x ∈ B ↔ y ∈ B := by
  have he := eg_sum_of_isCycle h hB
  rw [Finset.sum_pair hxy] at he
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp_all

theorem eg_pair_cycle_point {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L)
    {x y : α} (hxy : x ≠ y) (h : IsCycle L {x, y}) : y ∈ point L x := by
  have hx : x ∈ ground L := h.1 (by simp)
  rw [mem_point_iff hL hbin hx]
  exact ⟨h.1 (by simp), fun B hB => eg_pair_cycle_mem_iff hxy h hB⟩

theorem eg_point_pair_cycle {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L)
    {x y : α} (hx : x ∈ ground L) (hxy : x ≠ y) (hy : y ∈ point L x) : IsCycle L {x, y} := by
  rw [mem_point_iff hL hbin hx] at hy
  refine eg_isCycle_of_sum ?_ fun B hB => ?_
  · intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy.1
  · rw [Finset.sum_pair hxy]
    have := hy.2 B hB
    by_cases hxB : x ∈ B <;> simp_all

/-- `x ∉ B ∈ b(L)` implies no element parallel to `x` lies in `B`. -/
theorem eg_point_not_mem {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L)
    {x w : α} (hx : x ∈ ground L) (hw : w ∈ point L x) {B : Finset α} (hB : B ∈ blocker L)
    (hxB : x ∉ B) : w ∉ B := by
  rw [mem_point_iff hL hbin hx] at hw
  exact fun h => hxB ((hw.2 B hB).2 h)

theorem eg_point_mem_iff {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L)
    {x w : α} (hx : x ∈ ground L) (hw : w ∈ point L x) {B : Finset α} (hB : B ∈ blocker L) :
    x ∈ B ↔ w ∈ B := by
  rw [mem_point_iff hL hbin hx] at hw
  exact hw.2 B hB

theorem eg_card_symmDiff_inter_mod (S T B : Finset α) :
    (symmDiff S T ∩ B).card % 2 = ((S ∩ B).card + (T ∩ B).card) % 2 := by
  have e : symmDiff S T ∩ B = ((S ∩ B) \ (T ∩ B)) ∪ ((T ∩ B) \ (S ∩ B)) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_union,
      Finset.mem_sdiff]; tauto
  have hd : Disjoint ((S ∩ B) \ (T ∩ B)) ((T ∩ B) \ (S ∩ B)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
  rw [e, Finset.card_union_of_disjoint hd]
  have a1 := Finset.card_sdiff_add_card_inter (S ∩ B) (T ∩ B)
  have a2 := Finset.card_sdiff_add_card_inter (T ∩ B) (S ∩ B)
  rw [Finset.inter_comm (T ∩ B)] at a2
  omega

/-- Symmetric difference of members of `L` is a cycle. -/
theorem eg_symmDiff_mem_isCycle {L : Finset (Finset α)} (hbin : IsBinary L) {A A' : Finset α}
    (hA : A ∈ L) (hA' : A' ∈ L) : IsCycle L (symmDiff A A') := by
  refine ⟨?_, fun B hB => ?_⟩
  · intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨h, -⟩ | ⟨h, -⟩
    · exact subset_ground hA h
    · exact subset_ground hA' h
  · have h1 := Nat.odd_iff.1 (hbin A hA B hB)
    have h2 := Nat.odd_iff.1 (hbin A' hA' B hB)
    have := eg_card_symmDiff_inter_mod A A' B
    rw [Nat.even_iff]; omega

/-- Symmetric difference of a member and a cycle meets every member of `b(L)` oddly, hence
includes a member of `L`. -/
theorem eg_exists_mem_sub_symmDiff {L : Finset (Finset α)} (hbin : IsBinary L) {A C : Finset α}
    (hA : A ∈ L) (hC : IsCycle L C) : ∃ A' ∈ L, A' ⊆ symmDiff A C := by
  apply exists_mem_subset_of_meets_blocker
  intro B hB
  have h1 := Nat.odd_iff.1 (hbin A hA B hB)
  have h2 := Nat.even_iff.1 (hC.2 B hB)
  have := eg_card_symmDiff_inter_mod A C B
  rw [Finset.inter_comm]
  apply Finset.card_pos.1
  omega

/-! ### More small helpers -/

theorem eg_pair_even {u v : α} (huv : u ≠ v) {B : Finset α} (h : Even ({u, v} ∩ B).card) :
    (u ∈ B ↔ v ∈ B) := by
  rw [eg_card_inter, Finset.sum_pair huv] at h
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp_all

theorem eg_even_other {S B : Finset α} (h : Even (S ∩ B).card) {e : α} (he : e ∈ S)
    (heB : e ∈ B) : ∃ g ∈ S, g ∈ B ∧ g ≠ e := by
  by_contra hcon
  push Not at hcon
  have : S ∩ B = {e} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact hcon x h1 h2
    · rintro rfl; exact ⟨he, heB⟩
  rw [this] at h; simp at h

theorem eg_four_iff {L : Finset (Finset α)} {a u c v : α} (h : IsCycle L {a, u, c, v})
    {B : Finset α} (hB : B ∈ blocker L) (ha : a ∉ B) (hc : c ∉ B) (huv : u ≠ v) :
    (u ∈ B ↔ v ∈ B) := by
  apply eg_pair_even huv
  have : ({a, u, c, v} : Finset α) ∩ B = {u, v} ∩ B := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1 | h1, h2⟩
      · subst h1; exact absurd h2 ha
      · exact ⟨Or.inl h1, h2⟩
      · subst h1; exact absurd h2 hc
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨Or.inr (Or.inl h1), h2⟩
      · exact ⟨Or.inr (Or.inr (Or.inr h1)), h2⟩
  rw [← this]; exact h.2 B hB

theorem eg_symmDiff_cycle_eq {L : Finset (Finset α)} {S T U : Finset α} (hS : IsCycle L S)
    (hT : IsCycle L T) (h : ∀ x, x ∈ U ↔ (x ∈ S ↔ x ∉ T)) : IsCycle L U := by
  have := isCycle_symmDiff hS hT
  convert this using 1
  ext x; rw [h x, Finset.mem_symmDiff]; tauto

theorem eg_swap_cyc {L : Finset (Finset α)} {s : Finset α} {a r : α}
    (hD : IsCycle L (insert a s)) (has : a ∉ s) (hrs : r ∉ s) (hc : a = r ∨ IsCycle L {a, r}) :
    IsCycle L (insert r s) := by
  by_cases h : a = r
  · subst h; exact hD
  · refine eg_symmDiff_cycle_eq hD (hc.resolve_left h) fun x => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | hx)
      · exact ⟨fun h' => absurd (h'.resolve_right hrs) (Ne.symm h), fun _ => by tauto⟩
      · refine ⟨fun _ => ?_, fun _ => Or.inr hx⟩
        rintro (rfl | rfl)
        · exact has hx
        · exact hrs hx
    · intro hx
      by_cases hxa : x = a
      · subst hxa; exact absurd (hx.1 (Or.inl rfl)) (by tauto)
      by_cases hxr : x = r
      · exact Or.inl hxr
      · right
        exact (hx.2 (by tauto)).resolve_left hxa

theorem eg_swap {L : Finset (Finset α)} (hL : IsClutter L) (hbin : IsBinary L) {s : Finset α}
    {a r : α} (hD : IsCycle L (insert a s)) (has : a ∉ s) (hrs : r ∉ s) (hr : r ∈ ground L)
    (hra : a ∈ point L r) : IsCycle L (insert r s) := by
  refine eg_swap_cyc hD has hrs ?_
  by_cases h : a = r
  · exact Or.inl h
  · right
    have := eg_point_pair_cycle hL hbin hr (Ne.symm h) hra
    rwa [Finset.pair_comm] at this

/-! ### Blocks -/

section blocks
variable {L : Finset (Finset α)}

theorem eg_Zset_sub_ground : Zset L ⊆ ground L := Finset.filter_subset _ _

theorem eg_blk_rep {Zi : Finset α} (hZi : Zi ∈ Zblocks L) : ∃ z ∈ Zset L, Zi = Zblock L z := by
  unfold Zblocks at hZi
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hZi
  exact ⟨z, hz, rfl⟩

theorem eg_mem_zblock_self (z : α) : z ∈ Zblock L z :=
  Finset.mem_union_left _ (mem_point_self L z)

theorem eg_blk_mem_blocks {z : α} (hz : z ∈ Zset L) : Zblock L z ∈ Zblocks L :=
  Finset.mem_image_of_mem _ hz

theorem eg_blk_sub (hL : MinCE L) {Zi : Finset α} (hZi : Zi ∈ Zblocks L) : Zi ⊆ Zset L := by
  obtain ⟨z, hz, rfl⟩ := eg_blk_rep hZi
  exact (zblock_spec L hL z hz).2.1

theorem eg_blk_eq (hL : MinCE L) {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {w : α} (hw : w ∈ Zi) :
    Zblock L w = Zi := by
  obtain ⟨z, hz, rfl⟩ := eg_blk_rep hZi
  exact (zblock_spec L hL z hz).2.2.1 w hw

theorem eg_blk_disj (hL : MinCE L) {Zi Zj : Finset α} (hZi : Zi ∈ Zblocks L)
    (hZj : Zj ∈ Zblocks L) (hne : Zi ≠ Zj) : Disjoint Zi Zj :=
  Finset.disjoint_left.2 fun _ h1 h2 =>
    hne ((eg_blk_eq hL hZi h1).symm.trans (eg_blk_eq hL hZj h2))

theorem eg_blk_of_mem (hL : MinCE L) {Zi Zj : Finset α} (hZi : Zi ∈ Zblocks L)
    (hZj : Zj ∈ Zblocks L) {w : α} (h1 : w ∈ Zi) (h2 : w ∈ Zj) : Zi = Zj :=
  (eg_blk_eq hL hZi h1).symm.trans (eg_blk_eq hL hZj h2)

theorem eg_blk_pts (hL : MinCE L) {Zi : Finset α} (hZi : Zi ∈ Zblocks L) :
    ∃ x y, x ∈ Zi ∧ y ∈ Zi ∧ y ∉ point L x ∧ Zi = point L x ∪ point L y ∧
      Arrow L x y ∧ Arrow L y x := by
  obtain ⟨z, hz, rfl⟩ := eg_blk_rep hZi
  obtain ⟨⟨y, _, hyz, hzy, heq, hdisj, _⟩, _⟩ := zblock_spec L hL z hz
  refine ⟨z, y, eg_mem_zblock_self z, ?_, ?_, heq, hzy, hyz⟩
  · rw [heq]; exact Finset.mem_union_right _ (mem_point_self L y)
  · exact fun h => Finset.disjoint_left.1 hdisj h (mem_point_self L y)

theorem eg_point_sub_blk (hL : MinCE L) {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {w : α}
    (hw : w ∈ Zi) : point L w ⊆ Zi := by
  rw [← eg_blk_eq hL hZi hw]; exact Finset.subset_union_left

theorem eg_blk_mb (hL : MinCE L) {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {B : Finset α}
    (hB : B ∈ mb L) (hne : (B ∩ Zi).Nonempty) : Zi ⊆ B := by
  obtain ⟨z, hz, rfl⟩ := eg_blk_rep hZi
  exact (zblock_spec L hL z hz).2.2.2.2 B hB hne

theorem eg_no_arrow (hL : MinCE L) {Zi Zj : Finset α} (hZi : Zi ∈ Zblocks L)
    (hZj : Zj ∈ Zblocks L) (hne : Zi ≠ Zj) {a b : α} (ha : a ∈ Zi) (hb : b ∈ Zj) :
    ¬ Arrow L a b := by
  intro h
  have hbZ : b ∈ Zset L := eg_blk_sub hL hZj hb
  have haZ : a ∈ Zset L := eg_blk_sub hL hZi ha
  have := ((zblock_spec L hL b hbZ).2.2.2.1 a haZ).1 h
  rw [eg_blk_eq hL hZj hb] at this
  exact Finset.disjoint_left.1 (eg_blk_disj hL hZi hZj hne) ha this.1

theorem eg_sep (hL : MinCE L) {Zi Zj : Finset α} (hZi : Zi ∈ Zblocks L)
    (hZj : Zj ∈ Zblocks L) (hne : Zi ≠ Zj) {a b : α} (ha : a ∈ Zi) (hb : b ∈ Zj) :
    ∃ B ∈ mb L, a ∈ B ∧ b ∉ B := by
  by_contra hcon
  push Not at hcon
  apply eg_no_arrow hL hZi hZj hne ha hb
  refine ⟨eg_Zset_sub_ground (eg_blk_sub hL hZi ha), eg_Zset_sub_ground (eg_blk_sub hL hZj hb),
    hcon, fun h => ?_⟩
  exact Finset.disjoint_left.1 (eg_blk_disj hL hZi hZj hne) (eg_point_sub_blk hL hZi ha h) hb

theorem eg_ustar_sub {Zi : Finset α} : Ustar L Zi ⊆ Ublock L Zi := Finset.filter_subset _ _

theorem eg_ublock_sub {Zi : Finset α} : Ublock L Zi ⊆ ground L \ Zset L := Finset.filter_subset _ _

theorem eg_ustar_ground {Zi : Finset α} {u : α} (hu : u ∈ Ustar L Zi) : u ∈ ground L :=
  (Finset.mem_sdiff.1 (eg_ublock_sub (eg_ustar_sub hu))).1

theorem eg_ustar_notZ {Zi : Finset α} {u : α} (hu : u ∈ Ustar L Zi) : u ∉ Zset L :=
  (Finset.mem_sdiff.1 (eg_ublock_sub (eg_ustar_sub hu))).2

theorem eg_ustar_ne {Zi Zj : Finset α} (hne : Zi ≠ Zj) {u v : α} (hu : u ∈ Ustar L Zi)
    (hv : v ∈ Ustar L Zj) : u ≠ v := by
  rintro rfl
  have h1 := (Finset.mem_filter.1 (eg_ustar_sub hu)).2
  have h2 := (Finset.mem_filter.1 (eg_ustar_sub hv)).2
  exact hne (h1.symm.trans h2)

end blocks

end SeymourMFMC.Binary

-- ===== part B =====
namespace SeymourMFMC.Binary

variable {α : Type*} [DecidableEq α]

/-- The data of the end game: representatives `x_i, y_i` of each block, and the system
`V_i = {v_{i1}, …, v_{it}}` of Seymour (p. 217), indexed by `V1`. -/
structure EgData (L : Finset (Finset α)) where
  px : Finset α → α
  py : Finset α → α
  px_mem : ∀ Zi ∈ Zblocks L, px Zi ∈ Zi
  py_mem : ∀ Zi ∈ Zblocks L, py Zi ∈ Zi
  py_np : ∀ Zi ∈ Zblocks L, py Zi ∉ point L (px Zi)
  blk : ∀ Zi ∈ Zblocks L, Zi = point L (px Zi) ∪ point L (py Zi)
  V1 : Finset α
  vv : Finset α → α → α
  vv_ustar : ∀ Zi ∈ Zblocks L, ∀ k ∈ V1, vv Zi k ∈ Ustar L Zi
  vv_imp : ∀ Zi ∈ Zblocks L, ∀ Zj ∈ Zblocks L, Zi ≠ Zj → ∀ k ∈ V1,
    Imp L Zi (vv Zi k) (vv Zj k)
  vv_cyc : ∀ Zi ∈ Zblocks L, ∀ Zj ∈ Zblocks L, Zi ≠ Zj → ∀ k ∈ V1,
    ∃ a, (a = px Zi ∨ a = py Zi) ∧ ∃ c, (c = px Zj ∨ c = py Zj) ∧
      IsCycle L {a, vv Zi k, c, vv Zj k}
  Bk : α → Finset α
  Bk_mem : ∀ k ∈ V1, Bk k ∈ blocker L
  Bk_Z : ∀ k ∈ V1, Disjoint (Bk k) (Zset L)
  Bk_col : ∀ k ∈ V1, ∀ Zi ∈ Zblocks L, ∀ k' ∈ V1, (vv Zi k' ∈ Bk k ↔ k' = k)
  cover : ∀ B ∈ blocker L, Disjoint B (Zset L) → ∃ k ∈ V1, ∀ Zi ∈ Zblocks L, vv Zi k ∈ B

theorem eg_cyc_normalize {L : Finset (Finset α)} (hL : MinCE L) {Zi Zj : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj) {u v xi xj : α}
    (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (hxi : xi ∈ Zi) (hxj : xj ∈ Zj)
    (hC : IsCycle L {xi, u, xj, v}) {ri rj : α} (hri : ri ∈ Zi) (hrj : rj ∈ Zj)
    (hxri : xi ∈ point L ri) (hxrj : xj ∈ point L rj) : IsCycle L {ri, u, rj, v} := by
  have hcl := hL.clutter
  have hbin := hL.binary
  have hdisj := eg_blk_disj hL hZi hZj hij
  have hZ : ∀ {w Zk}, Zk ∈ Zblocks L → w ∈ Zk → w ∈ Zset L := fun h hw => eg_blk_sub hL h hw
  have hne : ∀ {w Zk}, Zk ∈ Zblocks L → w ∈ Zk → ∀ {t Zl}, t ∈ Ustar L Zl → w ≠ t :=
    fun h hw _ _ ht hwt => eg_ustar_notZ ht (hwt ▸ hZ h hw)
  have hdj : ∀ {a b}, a ∈ Zi → b ∈ Zj → a ≠ b := fun ha hb hab =>
    Finset.disjoint_left.1 hdisj ha (hab ▸ hb)
  -- first swap `xi → ri`
  have h1 : IsCycle L (insert ri ({u, xj, v} : Finset α)) := by
    refine eg_swap hcl hbin hC ?_ ?_ (eg_Zset_sub_ground (hZ hZi hri)) hxri
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne hZi hxi hu, hdj hxi hxj, hne hZi hxi hv⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne hZi hri hu, hdj hri hxj, hne hZi hri hv⟩
  have h1' : IsCycle L (insert xj ({ri, u, v} : Finset α)) := by
    convert h1 using 1; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have h2 : IsCycle L (insert rj ({ri, u, v} : Finset α)) := by
    refine eg_swap hcl hbin h1' ?_ ?_ (eg_Zset_sub_ground (hZ hZj hrj)) hxrj
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hdj hri hxj h.symm, hne hZj hxj hu, hne hZj hxj hv⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hdj hri hrj h.symm, hne hZj hrj hu, hne hZj hrj hv⟩
  convert h2 using 1; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem eg_rep_of_mem {L : Finset (Finset α)} {px py : α} {Zi : Finset α}
    (hblk : Zi = point L px ∪ point L py) {x : α} (hx : x ∈ Zi) :
    ∃ r, (r = px ∨ r = py) ∧ x ∈ point L r := by
  rw [hblk, Finset.mem_union] at hx
  rcases hx with h | h
  · exact ⟨px, Or.inl rfl, h⟩
  · exact ⟨py, Or.inr rfl, h⟩

theorem eg_exists_data {L : Finset (Finset α)} (hL : MinCE L) : Nonempty (EgData L) := by
  classical
  have hcl := hL.clutter
  have hbin := hL.binary
  have h4 := claim_5_17 L hL
  obtain ⟨Zb, hZb⟩ : (Zblocks L).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨x0, -, -, -, -, -, -, -⟩ := eg_blk_pts hL hZb
  -- representatives
  have hrep : ∀ Zi : Finset α, ∃ p : α × α, Zi ∈ Zblocks L →
      p.1 ∈ Zi ∧ p.2 ∈ Zi ∧ p.2 ∉ point L p.1 ∧ Zi = point L p.1 ∪ point L p.2 := by
    intro Zi
    by_cases hZi : Zi ∈ Zblocks L
    · obtain ⟨x, y, hx, hy, hxy, he, -, -⟩ := eg_blk_pts hL hZi
      exact ⟨(x, y), fun _ => ⟨hx, hy, hxy, he⟩⟩
    · exact ⟨(x0, x0), fun h => absurd h hZi⟩
  choose pr hpr using hrep
  -- V1
  let P : Finset α → Prop := fun W => ∀ B ∈ blocker L, (B ∩ (Zset L ∪ W)).Nonempty
  obtain ⟨V1, hV1sub, hPV1, hV1min⟩ :=
    bas_exists_minimal_subset P _ (Ustar L Zb) rfl (claim_5_19 L hL Zb hZb)
  -- B_k
  have hBk : ∀ k : α, ∃ B : Finset α, k ∈ V1 → B ∈ blocker L ∧ Disjoint B (Zset L) ∧
      k ∈ B ∧ ∀ k' ∈ V1, k' ∈ B → k' = k := by
    intro k
    by_cases hk : k ∈ V1
    · have := hV1min (V1.erase k) (Finset.erase_ssubset hk)
      simp only [P, not_forall] at this
      obtain ⟨B, hB, hBn⟩ := this
      rw [Finset.not_nonempty_iff_eq_empty] at hBn
      have hmem : ∀ x ∈ B, x ∉ Zset L ∧ x ∉ V1.erase k := by
        intro x hx
        have : x ∉ B ∩ (Zset L ∪ V1.erase k) := by rw [hBn]; simp
        simp only [Finset.mem_inter, Finset.mem_union, not_and, not_or] at this
        exact this hx
      refine ⟨B, fun _ => ⟨hB, Finset.disjoint_left.2 fun x hx => (hmem x hx).1, ?_, ?_⟩⟩
      · obtain ⟨x, hx⟩ := hPV1 B hB
        rw [Finset.mem_inter, Finset.mem_union] at hx
        rcases hx.2 with h | h
        · exact absurd h (hmem x hx.1).1
        · by_contra hkB
          have := (hmem x hx.1).2
          rw [Finset.mem_erase] at this
          exact this ⟨fun hxk => hkB (hxk ▸ hx.1), h⟩
      · intro k' hk' hk'B
        by_contra hne
        exact (hmem k' hk'B).2 (Finset.mem_erase.2 ⟨hne, hk'⟩)
    · exact ⟨∅, fun h => absurd h hk⟩
  choose Bk hBk using hBk
  -- v_{ik}
  have hvex : ∀ Zi : Finset α, ∀ k : α, ∃ v : α, Zi ∈ Zblocks L → Zi ≠ Zb → k ∈ V1 →
      v ∈ Bk k ∧ v ∈ Ustar L Zi ∧ Imp L Zi v k ∧ Imp L Zb k v := by
    intro Zi k
    by_cases h : Zi ∈ Zblocks L ∧ Zi ≠ Zb ∧ k ∈ V1
    · obtain ⟨hZi, hne, hk⟩ := h
      obtain ⟨hB, hBZ, hkB, -⟩ := hBk k hk
      obtain ⟨v, hv, hvk⟩ := claim_5_28 L hL Zb Zi hZb hZi (Ne.symm hne) k (hV1sub hk)
        (Bk k) hB hkB hBZ
      rw [Finset.mem_inter] at hv
      have hkv := claim_5_29 L hL Zi Zb hZi hZb hne v k hv.2 (hV1sub hk) hvk (Bk k) hB hv.1 hBZ
      exact ⟨v, fun _ _ _ => ⟨hv.1, hv.2, hvk, hkv⟩⟩
    · exact ⟨x0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose f hf using hvex
  let vv : Finset α → α → α := fun Zi k => if Zi = Zb then k else f Zi k
  have vv_ustar : ∀ Zi ∈ Zblocks L, ∀ k ∈ V1, vv Zi k ∈ Ustar L Zi := by
    intro Zi hZi k hk
    by_cases h : Zi = Zb
    · subst h; simp only [vv, if_pos rfl]; exact hV1sub hk
    · simp only [vv, if_neg h]; exact (hf Zi k hZi h hk).2.1
  have vv_imp : ∀ Zi ∈ Zblocks L, ∀ Zj ∈ Zblocks L, Zi ≠ Zj → ∀ k ∈ V1,
      Imp L Zi (vv Zi k) (vv Zj k) := by
    intro Zi hZi Zj hZj hij k hk
    by_cases hi : Zi = Zb
    · subst hi
      have hj : Zj ≠ Zi := Ne.symm hij
      simp only [vv, if_pos rfl, if_neg hj]
      exact (hf Zj k hZj hj hk).2.2.2
    · by_cases hj : Zj = Zb
      · subst hj
        simp only [vv, if_pos rfl, if_neg hi]
        exact (hf Zi k hZi hi hk).2.2.1
      · simp only [vv, if_neg hi, if_neg hj]
        have hfi := hf Zi k hZi hi hk
        have hfj := hf Zj k hZj hj hk
        exact (claim_5_26 L hL Zi Zb Zj hZi hZb hZj hi (Ne.symm hj) hij (f Zi k) k (f Zj k)
          hfi.2.1 (hV1sub hk) hfj.2.1 hfi.2.2.1 hfi.2.2.2 hfj.2.2.2 hfj.2.2.1).1
  have vv_cyc : ∀ Zi ∈ Zblocks L, ∀ Zj ∈ Zblocks L, Zi ≠ Zj → ∀ k ∈ V1,
      ∃ a, (a = (pr Zi).1 ∨ a = (pr Zi).2) ∧ ∃ c, (c = (pr Zj).1 ∨ c = (pr Zj).2) ∧
        IsCycle L {a, vv Zi k, c, vv Zj k} := by
    intro Zi hZi Zj hZj hij k hk
    obtain ⟨xi, hxi, xj, hxj, hC⟩ := claim_5_24 L hL Zi Zj hZi hZj hij (vv Zi k) (vv Zj k)
      (vv_ustar Zi hZi k hk) (vv_ustar Zj hZj k hk) (vv_imp Zi hZi Zj hZj hij k hk)
      (vv_imp Zj hZj Zi hZi (Ne.symm hij) k hk)
    obtain ⟨ri, hri, hxri⟩ := eg_rep_of_mem (hpr Zi hZi).2.2.2 hxi
    obtain ⟨rj, hrj, hxrj⟩ := eg_rep_of_mem (hpr Zj hZj).2.2.2 hxj
    have hri' : ri ∈ Zi := by rcases hri with rfl | rfl; exacts [(hpr Zi hZi).1, (hpr Zi hZi).2.1]
    have hrj' : rj ∈ Zj := by rcases hrj with rfl | rfl; exacts [(hpr Zj hZj).1, (hpr Zj hZj).2.1]
    exact ⟨ri, hri, rj, hrj, eg_cyc_normalize hL hZi hZj hij (vv_ustar Zi hZi k hk)
      (vv_ustar Zj hZj k hk) hxi hxj hC.2.1 hri' hrj' hxri hxrj⟩
  -- column property
  have hrepZ : ∀ Zi ∈ Zblocks L, ∀ a, (a = (pr Zi).1 ∨ a = (pr Zi).2) → a ∈ Zset L := by
    intro Zi hZi a ha
    rcases ha with rfl | rfl
    exacts [eg_blk_sub hL hZi (hpr Zi hZi).1, eg_blk_sub hL hZi (hpr Zi hZi).2.1]
  have hcol : ∀ B ∈ blocker L, Disjoint B (Zset L) → ∀ Zi ∈ Zblocks L, ∀ k ∈ V1,
      (vv Zi k ∈ B ↔ k ∈ B) := by
    intro B hB hBZ Zi hZi k hk
    by_cases h : Zi = Zb
    · subst h; simp only [vv, if_pos rfl]
    · obtain ⟨a, ha, c, hc, hcyc⟩ := vv_cyc Zi hZi Zb hZb h k hk
      have hvb : vv Zb k = k := by simp only [vv, if_pos rfl]
      rw [hvb] at hcyc
      have hne : vv Zi k ≠ k := by
        intro he
        have := vv_ustar Zi hZi k hk
        rw [he] at this
        exact eg_ustar_ne h this (hV1sub hk) rfl
      exact eg_four_iff hcyc hB (fun haB => Finset.disjoint_left.1 hBZ haB (hrepZ Zi hZi a ha))
        (fun hcB => Finset.disjoint_left.1 hBZ hcB (hrepZ Zb hZb c hc)) hne
  refine ⟨{
      px := fun Zi => (pr Zi).1
      py := fun Zi => (pr Zi).2
      px_mem := fun Zi h => (hpr Zi h).1
      py_mem := fun Zi h => (hpr Zi h).2.1
      py_np := fun Zi h => (hpr Zi h).2.2.1
      blk := fun Zi h => (hpr Zi h).2.2.2
      V1 := V1
      vv := vv
      vv_ustar := vv_ustar
      vv_imp := vv_imp
      vv_cyc := vv_cyc
      Bk := Bk
      Bk_mem := fun k hk => (hBk k hk).1
      Bk_Z := fun k hk => (hBk k hk).2.1
      Bk_col := ?_
      cover := ?_ }⟩
  · intro k hk Zi hZi k' hk'
    rw [hcol (Bk k) (hBk k hk).1 (hBk k hk).2.1 Zi hZi k' hk']
    exact ⟨(hBk k hk).2.2.2 k' hk', fun h => h ▸ (hBk k hk).2.2.1⟩
  · intro B hB hBZ
    obtain ⟨x, hx⟩ := hPV1 B hB
    rw [Finset.mem_inter, Finset.mem_union] at hx
    rcases hx.2 with h | h
    · exact absurd h (Finset.disjoint_left.1 hBZ hx.1)
    · exact ⟨x, h, fun Zi hZi => (hcol B hB hBZ Zi hZi x h).2 hx.1⟩

end SeymourMFMC.Binary

-- ===== part C =====
namespace SeymourMFMC.Binary

variable {α : Type*} [DecidableEq α]

namespace EgData

variable {L : Finset (Finset α)} (D : EgData L)

/-- `{x_i, y_i}`. -/
def P (Zi : Finset α) : Finset α := {D.px Zi, D.py Zi}

/-- `⋃_{i ∈ I} {x_i, y_i}` (this is `Z*` when `I` is the maximal index set). -/
def R (I : Finset (Finset α)) : Finset α := I.biUnion D.P

/-- `V_i = {v_{i1}, …, v_{it}}`. -/
def V (Zi : Finset α) : Finset α := D.V1.image (D.vv Zi)

/-- `I` is valid: every cycle inside `⋃_{i∈I} {x_i,y_i}` meets each `{x_j,y_j}` evenly
(equivalently, the only circuits there are the `{x_i,y_i,x_j,y_j}`). -/
def Valid (I : Finset (Finset α)) : Prop :=
  I ⊆ Zblocks L ∧ ∀ C ⊆ D.R I, IsCycle L C → ∀ j ∈ I, Even (C ∩ D.P j).card

/-- `I` is a maximal valid index set (with at least two blocks). -/
def IsMax (I : Finset (Finset α)) : Prop :=
  D.Valid I ∧ 2 ≤ I.card ∧ ∀ k ∈ Zblocks L, k ∉ I → ¬ D.Valid (insert k I)

end EgData

theorem eg_odd_le_two {n : ℕ} (h1 : Odd n) (h2 : n ≤ 2) : n = 1 := by
  rcases h1 with ⟨k, rfl⟩; omega

set_option linter.unusedSectionVars false

section C
variable {L : Finset (Finset α)} (hL : MinCE L) (D : EgData L)
include hL

theorem eg_mem_P {Zi : Finset α} {x : α} : x ∈ D.P Zi ↔ x = D.px Zi ∨ x = D.py Zi := by
  simp [EgData.P]

theorem eg_px_ne {Zi : Finset α} (hZi : Zi ∈ Zblocks L) : D.px Zi ≠ D.py Zi := by
  intro h; exact D.py_np Zi hZi (h ▸ mem_point_self L _)

theorem eg_P_sub {Zi : Finset α} (hZi : Zi ∈ Zblocks L) : D.P Zi ⊆ Zi := by
  intro x hx; rcases (eg_mem_P hL D).1 hx with rfl | rfl
  exacts [D.px_mem Zi hZi, D.py_mem Zi hZi]

theorem eg_P_card {Zi : Finset α} (hZi : Zi ∈ Zblocks L) : (D.P Zi).card = 2 := by
  simp [EgData.P, eg_px_ne hL D hZi]

theorem eg_P_Z {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {x : α} (hx : x ∈ D.P Zi) :
    x ∈ Zset L := eg_blk_sub hL hZi (eg_P_sub hL D hZi hx)

theorem eg_P_ground {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {x : α} (hx : x ∈ D.P Zi) :
    x ∈ ground L := eg_Zset_sub_ground (eg_P_Z hL D hZi hx)

theorem eg_P_disj {Zi Zj : Finset α} (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L)
    (hij : Zi ≠ Zj) : Disjoint (D.P Zi) (D.P Zj) :=
  Finset.disjoint_of_subset_left (eg_P_sub hL D hZi)
    (Finset.disjoint_of_subset_right (eg_P_sub hL D hZj) (eg_blk_disj hL hZi hZj hij))

theorem eg_P_uniq {Zi Zj : Finset α} (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) {x : α}
    (h1 : x ∈ D.P Zi) (h2 : x ∈ D.P Zj) : Zi = Zj := by
  by_contra h; exact Finset.disjoint_left.1 (eg_P_disj hL D hZi hZj h) h1 h2

theorem eg_P_cycle2 {Zi Zj : Finset α} (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L)
    (hij : Zi ≠ Zj) : IsCycle L (D.P Zi ∪ D.P Zj) := by
  have h := claim_5_15 L hL Zi Zj hZi hZj hij (D.px Zi) (D.py Zi) (D.px Zj) (D.py Zj)
    (D.px_mem Zi hZi) (D.py_mem Zi hZi) (D.py_np Zi hZi) (D.px_mem Zj hZj) (D.py_mem Zj hZj)
    (D.py_np Zj hZj)
  have he : D.P Zi ∪ D.P Zj = {D.px Zi, D.py Zi, D.px Zj, D.py Zj} := by
    ext x; simp [EgData.P]; tauto
  rw [he]; exact h.2.1

theorem eg_P_circuit2 {Zi Zj : Finset α} (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L)
    (hij : Zi ≠ Zj) : IsCircuit L (D.P Zi ∪ D.P Zj) := by
  have h := claim_5_15 L hL Zi Zj hZi hZj hij (D.px Zi) (D.py Zi) (D.px Zj) (D.py Zj)
    (D.px_mem Zi hZi) (D.py_mem Zi hZi) (D.py_np Zi hZi) (D.px_mem Zj hZj) (D.py_mem Zj hZj)
    (D.py_np Zj hZj)
  have he : D.P Zi ∪ D.P Zj = {D.px Zi, D.py Zi, D.px Zj, D.py Zj} := by
    ext x; simp [EgData.P]; tauto
  rw [he]; exact h

theorem eg_cross_not_cycle {Zi Zj : Finset α} (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L)
    (hij : Zi ≠ Zj) {e f : α} (he : e ∈ Zi) (hf : f ∈ Zj) : ¬ IsCycle L {e, f} := by
  intro h
  have hne : e ≠ f := fun h' => Finset.disjoint_left.1 (eg_blk_disj hL hZi hZj hij) he (h' ▸ hf)
  have := eg_pair_cycle_point hL.clutter hL.binary hne h
  exact Finset.disjoint_left.1 (eg_blk_disj hL hZi hZj hij) (eg_point_sub_blk hL hZi he this) hf

theorem eg_not_cycle_card_one {S : Finset α} (hS : S.card = 1) : ¬ IsCycle L S := by
  intro h
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hS
  exact eg_singleton_not_cycle hL.clutter (h.1 (Finset.mem_singleton_self x)) h

theorem eg_one_shape {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {S : Finset α} (hS : IsCycle L S)
    (hsub : S ⊆ D.P Zi) (hodd : Odd (S ∩ D.P Zi).card) : False := by
  rw [Finset.inter_eq_left.2 hsub] at hodd
  have := eg_odd_le_two hodd ((Finset.card_le_card hsub).trans (eg_P_card hL D hZi).le)
  exact eg_not_cycle_card_one hL this hS

theorem eg_two_shape {Zi Zj : Finset α} (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L)
    (hij : Zi ≠ Zj) {S : Finset α} (hS : IsCycle L S) (hsub : S ⊆ D.P Zi ∪ D.P Zj)
    (h1 : Odd (S ∩ D.P Zi).card) (h2 : Odd (S ∩ D.P Zj).card) : False := by
  have c1 := eg_odd_le_two h1 ((Finset.card_le_card Finset.inter_subset_right).trans
    (eg_P_card hL D hZi).le)
  have c2 := eg_odd_le_two h2 ((Finset.card_le_card Finset.inter_subset_right).trans
    (eg_P_card hL D hZj).le)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 c1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 c2
  have haS : a ∈ S ∩ D.P Zi := by rw [ha]; simp
  have hbS : b ∈ S ∩ D.P Zj := by rw [hb]; simp
  have hSe : S = {a, b} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rcases Finset.mem_union.1 (hsub hx) with h | h
      · have : x ∈ S ∩ D.P Zi := Finset.mem_inter.2 ⟨hx, h⟩
        rw [ha] at this; exact Or.inl (Finset.mem_singleton.1 this)
      · have : x ∈ S ∩ D.P Zj := Finset.mem_inter.2 ⟨hx, h⟩
        rw [hb] at this; exact Or.inr (Finset.mem_singleton.1 this)
    · rintro (rfl | rfl)
      exacts [(Finset.mem_inter.1 haS).1, (Finset.mem_inter.1 hbS).1]
  rw [hSe] at hS
  exact eg_cross_not_cycle hL hZi hZj hij (eg_P_sub hL D hZi (Finset.mem_inter.1 haS).2)
    (eg_P_sub hL D hZj (Finset.mem_inter.1 hbS).2) hS

theorem eg_mem_R {I : Finset (Finset α)} {x : α} : x ∈ D.R I ↔ ∃ j ∈ I, x ∈ D.P j := by
  simp [EgData.R]

theorem eg_R_Z {I : Finset (Finset α)} (hI : I ⊆ Zblocks L) : D.R I ⊆ Zset L := by
  intro x hx; obtain ⟨j, hj, hx⟩ := (eg_mem_R hL D).1 hx; exact eg_P_Z hL D (hI hj) hx

theorem eg_P_sub_R {I : Finset (Finset α)} {j : Finset α} (hj : j ∈ I) : D.P j ⊆ D.R I :=
  fun _ hx => (eg_mem_R hL D).2 ⟨j, hj, hx⟩

theorem eg_R_disj_P {I : Finset (Finset α)} (hI : I ⊆ Zblocks L) {j : Finset α}
    (hj : j ∈ Zblocks L) (hjI : j ∉ I) : Disjoint (D.R I) (D.P j) := by
  refine Finset.disjoint_left.2 fun x hx hxj => ?_
  obtain ⟨m, hm, hxm⟩ := (eg_mem_R hL D).1 hx
  exact hjI (eg_P_uniq hL D hj (hI hm) hxj hxm ▸ hm)

theorem eg_R_inter_P_of_not_mem {I : Finset (Finset α)} (hI : I ⊆ Zblocks L) {j : Finset α}
    (hj : j ∈ Zblocks L) (hjI : j ∉ I) {C : Finset α} (hC : C ⊆ D.R I) : C ∩ D.P j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  exact Finset.disjoint_left.1 (eg_R_disj_P hL D hI hj hjI) (hC (Finset.mem_inter.1 hx).1)
    (Finset.mem_inter.1 hx).2

/-- Symmetric difference with a full pair of pairs keeps all parities. -/
theorem eg_full_parity {a b j : Finset α} (ha : a ∈ Zblocks L) (hb : b ∈ Zblocks L)
    (hab : a ≠ b) (hj : j ∈ Zblocks L) (C : Finset α) :
    (symmDiff C (D.P a ∪ D.P b) ∩ D.P j).card % 2 = (C ∩ D.P j).card % 2 := by
  rw [eg_card_symmDiff_inter_mod]
  have : Even ((D.P a ∪ D.P b) ∩ D.P j).card := by
    by_cases hja : j = a
    · subst hja
      have : (D.P j ∪ D.P b) ∩ D.P j = D.P j := by
        rw [Finset.union_inter_distrib_right, Finset.inter_self,
          Finset.disjoint_iff_inter_eq_empty.1 (eg_P_disj hL D hb hj (Ne.symm hab)),
          Finset.union_empty]
      rw [this, eg_P_card hL D hj]; decide
    by_cases hjb : j = b
    · subst hjb
      have : (D.P a ∪ D.P j) ∩ D.P j = D.P j := by
        rw [Finset.union_inter_distrib_right, Finset.inter_self,
          Finset.disjoint_iff_inter_eq_empty.1 (eg_P_disj hL D ha hj hab), Finset.empty_union]
      rw [this, eg_P_card hL D hj]; decide
    have : (D.P a ∪ D.P b) ∩ D.P j = ∅ := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.1 (eg_P_disj hL D ha hj (Ne.symm hja)),
        Finset.disjoint_iff_inter_eq_empty.1 (eg_P_disj hL D hb hj (Ne.symm hjb)),
        Finset.union_empty]
    rw [this]; simp
  rcases this with ⟨k, hk⟩
  omega

theorem eg_R_even : ∀ n : ℕ, ∀ J : Finset (Finset α), J ⊆ Zblocks L → J.card = 2 * n →
    IsCycle L (D.R J) := by
  intro n
  induction n with
  | zero =>
    intro J _ hJ
    have : J = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    exact ⟨by simp [EgData.R], fun B _ => by simp [EgData.R]⟩
  | succ n ih =>
    intro J hJ hc
    obtain ⟨a, ha⟩ : J.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨b, hb⟩ : (J.erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
    have hab : b ≠ a := Finset.ne_of_mem_erase hb
    have hbJ : b ∈ J := Finset.mem_of_mem_erase hb
    set J2 := (J.erase a).erase b with hJ2
    have hc2 : J2.card = 2 * n := by
      rw [hJ2, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
    have hJ2s : J2 ⊆ Zblocks L := fun x hx => hJ (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase hx))
    have hcyc := ih J2 hJ2s hc2
    have hpair := eg_P_cycle2 hL D (hJ ha) (hJ hbJ) (Ne.symm hab)
    refine eg_symmDiff_cycle_eq hcyc hpair fun x => ?_
    simp only [eg_mem_R hL D, Finset.mem_union]
    constructor
    · rintro ⟨j, hj, hxj⟩
      by_cases hja : j = a
      · subst hja
        refine ⟨fun ⟨m, hm, hxm⟩ => ?_, fun h => absurd (Or.inl hxj) h⟩
        have := eg_P_uniq hL D (hJ ha) (hJ2s hm) hxj hxm
        subst this
        exact absurd rfl (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm))
      by_cases hjb : j = b
      · subst hjb
        refine ⟨fun ⟨m, hm, hxm⟩ => ?_, fun h => absurd (Or.inr hxj) h⟩
        have := eg_P_uniq hL D (hJ hbJ) (hJ2s hm) hxj hxm
        subst this
        exact absurd rfl (Finset.ne_of_mem_erase hm)
      · have hj2 : j ∈ J2 := Finset.mem_erase.2 ⟨hjb, Finset.mem_erase.2 ⟨hja, hj⟩⟩
        refine ⟨fun _ => ?_, fun _ => ⟨j, hj2, hxj⟩⟩
        rintro (h | h)
        · exact hja (eg_P_uniq hL D (hJ hj) (hJ ha) hxj h)
        · exact hjb (eg_P_uniq hL D (hJ hj) (hJ hbJ) hxj h)
    · intro h
      by_cases hx : ∃ j ∈ J2, x ∈ D.P j
      · obtain ⟨j, hj, hxj⟩ := hx
        exact ⟨j, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj), hxj⟩
      · have : x ∈ D.P a ∨ x ∈ D.P b := by
          by_contra h'; exact hx (h.2 h')
        rcases this with h' | h'
        exacts [⟨a, ha, h'⟩, ⟨b, hbJ, h'⟩]

theorem eg_R_cycle {J : Finset (Finset α)} (hJ : J ⊆ Zblocks L) (he : Even J.card) :
    IsCycle L (D.R J) := by
  obtain ⟨n, hn⟩ := he
  exact eg_R_even hL D n J hJ (by omega)

theorem eg_inter_P_cases {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {C : Finset α}
    (he : Even (C ∩ D.P Zi).card) : D.P Zi ⊆ C ∨ Disjoint (D.P Zi) C := by
  have hle : (C ∩ D.P Zi).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (eg_P_card hL D hZi).le
  rcases he with ⟨k, hk⟩
  have : (C ∩ D.P Zi).card = 0 ∨ (C ∩ D.P Zi).card = 2 := by omega
  rcases this with h | h
  · right
    rw [Finset.card_eq_zero] at h
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]; exact h
  · left
    have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : C ∩ D.P Zi ⊆ D.P Zi)
      (by rw [h, eg_P_card hL D hZi])
    rw [← this]; exact Finset.inter_subset_left

/-- Strip all (even) pairs of `J` from a cycle. -/
theorem eg_strip {J : Finset (Finset α)} (hJ : J ⊆ Zblocks L) {k : Finset α}
    (hk : k ∈ Zblocks L) (hkJ : k ∉ J) {C : Finset α} (hC : IsCycle L C)
    (he : ∀ j ∈ J, Even (C ∩ D.P j).card) :
    IsCycle L (C \ D.R J) ∨ IsCycle L (symmDiff (C \ D.R J) (D.P k)) := by
  set J' := J.filter (fun j => D.P j ⊆ C) with hJ'
  have hJ's : J' ⊆ Zblocks L := fun x hx => hJ (Finset.mem_of_mem_filter x hx)
  have hCR : ∀ x, x ∈ C \ D.R J ↔ (x ∈ C ↔ x ∉ D.R J') := by
    intro x
    simp only [Finset.mem_sdiff, eg_mem_R hL D, hJ', Finset.mem_filter]
    constructor
    · rintro ⟨hx, hn⟩
      exact ⟨fun _ ⟨j, ⟨hj, _⟩, hxj⟩ => hn ⟨j, hj, hxj⟩, fun _ => hx⟩
    · intro h
      by_cases hx : x ∈ C
      · refine ⟨hx, fun ⟨j, hj, hxj⟩ => h.1 hx ⟨j, ⟨hj, ?_⟩, hxj⟩⟩
        rcases eg_inter_P_cases hL D (hJ hj) (he j hj) with h' | h'
        · exact h'
        · exact absurd hx (Finset.disjoint_left.1 h' hxj)
      · exfalso
        have : ∃ j, (j ∈ J ∧ D.P j ⊆ C) ∧ x ∈ D.P j := by
          by_contra h''; exact hx (h.2 h'')
        obtain ⟨j, ⟨_, hjC⟩, hxj⟩ := this
        exact hx (hjC hxj)
  rcases Nat.even_or_odd J'.card with hev | hod
  · left
    exact eg_symmDiff_cycle_eq hC (eg_R_cycle hL D hJ's hev) hCR
  · right
    have hkJ' : k ∉ J' := fun h => hkJ (Finset.mem_of_mem_filter k h)
    have hev : Even (insert k J').card := by
      rw [Finset.card_insert_of_notMem hkJ']; exact hod.add_one
    have hins : insert k J' ⊆ Zblocks L := Finset.insert_subset hk hJ's
    refine eg_symmDiff_cycle_eq hC (eg_R_cycle hL D hins hev) fun x => ?_
    have hmi : x ∈ D.R (insert k J') ↔ x ∈ D.P k ∨ x ∈ D.R J' := by
      simp [EgData.R, Finset.biUnion_insert]
    have hdk : x ∈ D.P k → x ∉ D.R J' := fun hxk hx => by
      obtain ⟨j, hj, hxj⟩ := (eg_mem_R hL D).1 hx
      exact hkJ' (eg_P_uniq hL D hk (hJ's hj) hxk hxj ▸ hj)
    rw [Finset.mem_symmDiff, hCR x, hmi]
    tauto

theorem eg_odd_one {J : Finset (Finset α)} (hJ : J ⊆ Zblocks L) {C : Finset α}
    (hC : IsCycle L C) (hCJ : C ⊆ D.R J) {o : Finset α} (ho : o ∈ J)
    (hodd : Odd (C ∩ D.P o).card) (hev : ∀ j ∈ J, j ≠ o → Even (C ∩ D.P j).card) : False := by
  set E := J.erase o with hEdef
  have hE : E ⊆ Zblocks L := (Finset.erase_subset _ _).trans hJ
  have hoE : o ∉ E := Finset.notMem_erase o J
  have hevE : ∀ j ∈ E, Even (C ∩ D.P j).card := fun j hj =>
    hev j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  have hX : C \ D.R E ⊆ D.P o := by
    intro x hx; rw [Finset.mem_sdiff] at hx
    obtain ⟨j, hj, hxj⟩ := (eg_mem_R hL D).1 (hCJ hx.1)
    by_cases hjo : j = o
    · subst hjo; exact hxj
    · exact absurd ((eg_mem_R hL D).2 ⟨j, Finset.mem_erase.2 ⟨hjo, hj⟩, hxj⟩) hx.2
  have hXo : (C \ D.R E) ∩ D.P o = C ∩ D.P o := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, fun h => Finset.disjoint_left.1 (eg_R_disj_P hL D hE (hJ ho) hoE) h h3⟩, h3⟩
  rcases eg_strip hL D hE (hJ ho) hoE hC hevE with h | h
  · exact eg_one_shape hL D (hJ ho) h hX (by rw [hXo]; exact hodd)
  · refine eg_one_shape hL D (hJ ho) h ?_ ?_
    · intro x hx; rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
      exacts [hX h1, h1]
    · have := eg_card_symmDiff_inter_mod (C \ D.R E) (D.P o) (D.P o)
      rw [hXo, Finset.inter_self, eg_P_card hL D (hJ ho)] at this
      rw [Nat.odd_iff] at hodd ⊢; omega

theorem eg_odd_two {J : Finset (Finset α)} (hJ : J ⊆ Zblocks L) {C : Finset α}
    (hC : IsCycle L C) (hCJ : C ⊆ D.R J) {o1 o2 : Finset α} (ho1 : o1 ∈ J) (ho2 : o2 ∈ J)
    (h12 : o1 ≠ o2) (hodd1 : Odd (C ∩ D.P o1).card) (hodd2 : Odd (C ∩ D.P o2).card)
    (hev : ∀ j ∈ J, j ≠ o1 → j ≠ o2 → Even (C ∩ D.P j).card) : False := by
  set E := (J.erase o1).erase o2 with hEdef
  have hE : E ⊆ Zblocks L :=
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hJ
  have ho1E : o1 ∉ E := fun h => Finset.notMem_erase o1 J (Finset.mem_of_mem_erase h)
  have ho2E : o2 ∉ E := Finset.notMem_erase o2 _
  have hevE : ∀ j ∈ E, Even (C ∩ D.P j).card := fun j hj =>
    hev j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
  have hX : C \ D.R E ⊆ D.P o1 ∪ D.P o2 := by
    intro x hx; rw [Finset.mem_sdiff] at hx
    obtain ⟨j, hj, hxj⟩ := (eg_mem_R hL D).1 (hCJ hx.1)
    by_cases hjo : j = o1
    · subst hjo; exact Finset.mem_union_left _ hxj
    by_cases hjo2 : j = o2
    · subst hjo2; exact Finset.mem_union_right _ hxj
    exact absurd ((eg_mem_R hL D).2 ⟨j, Finset.mem_erase.2 ⟨hjo2, Finset.mem_erase.2 ⟨hjo, hj⟩⟩,
      hxj⟩) hx.2
  have hXo : ∀ o, o ∈ Zblocks L → o ∉ E → (C \ D.R E) ∩ D.P o = C ∩ D.P o := by
    intro o ho hoE
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, fun h => Finset.disjoint_left.1 (eg_R_disj_P hL D hE ho hoE) h h3⟩, h3⟩
  rcases eg_strip hL D hE (hJ ho1) ho1E hC hevE with h | h
  · exact eg_two_shape hL D (hJ ho1) (hJ ho2) h12 h hX
      (by rw [hXo o1 (hJ ho1) ho1E]; exact hodd1) (by rw [hXo o2 (hJ ho2) ho2E]; exact hodd2)
  · refine eg_two_shape hL D (hJ ho1) (hJ ho2) h12 h ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
      exacts [hX h1, Finset.mem_union_left _ h1]
    · have := eg_card_symmDiff_inter_mod (C \ D.R E) (D.P o1) (D.P o1)
      rw [hXo o1 (hJ ho1) ho1E, Finset.inter_self, eg_P_card hL D (hJ ho1)] at this
      rw [Nat.odd_iff] at hodd1 ⊢; omega
    · have := eg_card_symmDiff_inter_mod (C \ D.R E) (D.P o1) (D.P o2)
      rw [hXo o2 (hJ ho2) ho2E, Finset.disjoint_iff_inter_eq_empty.1
        (eg_P_disj hL D (hJ ho1) (hJ ho2) h12)] at this
      rw [Nat.odd_iff] at hodd2 ⊢; simp at this; omega

theorem eg_R_pair {a b : Finset α} : D.R {a, b} = D.P a ∪ D.P b := by
  simp [EgData.R]

theorem eg_valid_pair {a b : Finset α} (ha : a ∈ Zblocks L) (hb : b ∈ Zblocks L)
    (hab : a ≠ b) : D.Valid {a, b} := by
  refine ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb), fun C hC hcyc j hj => ?_⟩
  rw [eg_R_pair hL D] at hC
  have hQ := eg_P_circuit2 hL D ha hb hab
  by_cases hCe : C = ∅
  · subst hCe; simp
  have hCQ : C = D.P a ∪ D.P b := by
    by_contra hne
    exact hQ.2.2 C (Finset.mem_ssubsets.2 (Finset.ssubset_iff_subset_ne.2 ⟨hC, hne⟩))
      (Finset.nonempty_iff_ne_empty.2 hCe) hcyc
  subst hCQ
  have hj' : j ∈ Zblocks L := by
    rcases Finset.mem_insert.1 hj with rfl | h
    · exact ha
    · rw [Finset.mem_singleton.1 h]; exact hb
  have : (D.P a ∪ D.P b) ∩ D.P j = D.P j := by
    rw [Finset.inter_eq_right]
    rcases Finset.mem_insert.1 hj with rfl | h
    · exact Finset.subset_union_left
    · rw [Finset.mem_singleton.1 h]; exact Finset.subset_union_right
  rw [this, eg_P_card hL D hj']; decide

theorem eg_exists_max {J : Finset (Finset α)} (hJ : D.Valid J) (h2 : 2 ≤ J.card) :
    ∃ I, D.IsMax I ∧ J ⊆ I := by
  classical
  let F := (Zblocks L).powerset.filter (fun I => D.Valid I ∧ J ⊆ I)
  have hJF : J ∈ F := by
    rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨hJ.1, hJ, subset_refl _⟩
  obtain ⟨I, hIF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨J, hJF⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hIF
  refine ⟨I, ⟨hIF.2.1, h2.trans (Finset.card_le_card hIF.2.2), fun k hk hkI hv => ?_⟩, hIF.2.2⟩
  have := hmax (insert k I) (by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset hk hIF.1, hv, hIF.2.2.trans (Finset.subset_insert _ _)⟩)
  rw [Finset.card_insert_of_notMem hkI] at this; omega

theorem eg_P_third {k : Finset α} (hk : k ∈ Zblocks L) {x e f : α} (hx : x ∈ D.P k)
    (he : e ∈ D.P k) (hf : f ∈ D.P k) (hef : e ≠ f) (hxf : x ≠ f) : x = e := by
  have hne := eg_px_ne hL D hk
  rw [eg_mem_P hL D] at hx he hf
  rcases hx with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simp_all

theorem eg_R_insert {I : Finset (Finset α)} {k : Finset α} {x : α} :
    x ∈ D.R (insert k I) ↔ x ∈ D.P k ∨ x ∈ D.R I := by
  simp [EgData.R, Finset.biUnion_insert]

/-- For `k ∉ I` and `e ∈ {x_k, y_k}` there is a cycle `C` with `e ∈ C ⊆ Z* ∪ {e}`. -/
theorem eg_badcyc {I : Finset (Finset α)} (hI : D.IsMax I) {k : Finset α}
    (hk : k ∈ Zblocks L) (hkI : k ∉ I) {e : α} (he : e ∈ D.P k) :
    ∃ C, IsCycle L C ∧ C ⊆ D.R I ∪ {e} ∧ e ∈ C := by
  obtain ⟨hV, h2, hmax⟩ := hI
  have hIs := hV.1
  have hnv := hmax k hk hkI
  have hins : insert k I ⊆ Zblocks L := Finset.insert_subset hk hIs
  unfold EgData.Valid at hnv
  push Not at hnv
  obtain ⟨C, hCs, hC, j, hj, hodd⟩ := hnv hins
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨m, hm⟩ : I.Nonempty := by rw [← Finset.card_pos]; omega
  have hkm : k ≠ m := fun h => hkI (h ▸ hm)
  have hle : (C ∩ D.P k).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (eg_P_card hL D hk).le
  have hjI : j ≠ k → j ∈ I := fun h => (Finset.mem_insert.1 hj).resolve_left h
  have hcases : (C ∩ D.P k).card = 0 ∨ (C ∩ D.P k).card = 1 ∨ (C ∩ D.P k).card = 2 := by omega
  rcases hcases with h0 | h1 | h2'
  · exfalso
    rw [Finset.card_eq_zero] at h0
    have hCI : C ⊆ D.R I := by
      intro x hx
      rcases (eg_R_insert hL D).1 (hCs hx) with h | h
      · have : x ∈ C ∩ D.P k := Finset.mem_inter.2 ⟨hx, h⟩
        rw [h0] at this; simp at this
      · exact h
    have hjk : j ≠ k := by rintro rfl; rw [h0] at hodd; simp at hodd
    exact (Nat.not_even_iff_odd.2 hodd) (hV.2 C hCI hC j (hjI hjk))
  · obtain ⟨f, hf⟩ := Finset.card_eq_one.1 h1
    have hfC : f ∈ C := (Finset.mem_inter.1 (hf ▸ Finset.mem_singleton_self f)).1
    have hfk : f ∈ D.P k := (Finset.mem_inter.1 (hf ▸ Finset.mem_singleton_self f)).2
    have hCk : ∀ x ∈ C, x ∈ D.P k → x = f := fun x hx hxk => by
      have : x ∈ C ∩ D.P k := Finset.mem_inter.2 ⟨hx, hxk⟩
      rw [hf] at this; exact Finset.mem_singleton.1 this
    by_cases hfe : f = e
    · subst hfe
      refine ⟨C, hC, fun x hx => ?_, hfC⟩
      rcases (eg_R_insert hL D).1 (hCs hx) with h | h
      · rw [hCk x hx h]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ h
    · refine ⟨symmDiff C (D.P k ∪ D.P m),
        isCycle_symmDiff hC (eg_P_cycle2 hL D hk (hIs hm) hkm), fun x hx => ?_, ?_⟩
      · rw [Finset.mem_symmDiff] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases (eg_R_insert hL D).1 (hCs h1) with h | h
          · exact absurd (Finset.mem_union_left _ h) h2
          · exact Finset.mem_union_left _ h
        · rcases Finset.mem_union.1 h1 with h | h
          · have hxf : x ≠ f := fun h' => h2 (h' ▸ hfC)
            rw [eg_P_third hL D hk h he hfk (Ne.symm hfe) hxf]
            exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_left _ (eg_P_sub_R hL D hm h)
      · rw [Finset.mem_symmDiff]
        right
        exact ⟨Finset.mem_union_left _ he, fun h => hfe (hCk e h he).symm⟩
  · exfalso
    have hPk : D.P k ⊆ C := by
      have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : C ∩ D.P k ⊆ D.P k)
        (by rw [h2', eg_P_card hL D hk])
      rw [← this]; exact Finset.inter_subset_left
    have hjk : j ≠ k := by
      rintro rfl; rw [h2'] at hodd; exact absurd hodd (by decide)
    set C' := symmDiff C (D.P k ∪ D.P m)
    have hC' : IsCycle L C' := isCycle_symmDiff hC (eg_P_cycle2 hL D hk (hIs hm) hkm)
    have hC'I : C' ⊆ D.R I := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases (eg_R_insert hL D).1 (hCs h1) with h | h
        · exact absurd (Finset.mem_union_left _ h) h2
        · exact h
      · rcases Finset.mem_union.1 h1 with h | h
        · exact absurd (hPk h) h2
        · exact eg_P_sub_R hL D hm h
    have hpar := eg_full_parity hL D hk (hIs hm) hkm (hIs (hjI hjk)) C
    have hev := hV.2 C' hC'I hC' j (hjI hjk)
    change Even (symmDiff C (D.P k ∪ D.P m) ∩ D.P j).card at hev
    rw [Nat.odd_iff] at hodd; rw [Nat.even_iff] at hev; omega

/-- (N): a member of `b(L)` meeting `Z` meets `Z*`. -/
theorem eg_Nprime {I : Finset (Finset α)} (hI : D.IsMax I) {B : Finset α}
    (hB : B ∈ blocker L) {z : α} (hzB : z ∈ B) (hz : z ∈ Zset L) : (B ∩ D.R I).Nonempty := by
  have hZk : Zblock L z ∈ Zblocks L := eg_blk_mem_blocks hz
  have hzk : z ∈ Zblock L z := eg_mem_zblock_self z
  obtain ⟨r, hr, hzr⟩ := eg_rep_of_mem (D.blk _ hZk) hzk
  have hrP : r ∈ D.P (Zblock L z) := by rw [eg_mem_P hL D]; exact hr
  have hrB : r ∈ B :=
    (eg_point_mem_iff hL.clutter hL.binary (eg_P_ground hL D hZk hrP) hzr hB).2 hzB
  by_cases hkI : Zblock L z ∈ I
  · exact ⟨r, Finset.mem_inter.2 ⟨hrB, eg_P_sub_R hL D hkI hrP⟩⟩
  · obtain ⟨C, hC, hCs, hrC⟩ := eg_badcyc hL D hI hZk hkI hrP
    obtain ⟨g, hgC, hgB, hgr⟩ := eg_even_other (hC.2 B hB) hrC hrB
    rcases Finset.mem_union.1 (hCs hgC) with h | h
    · exact ⟨g, Finset.mem_inter.2 ⟨hgB, h⟩⟩
    · exact absurd (Finset.mem_singleton.1 h) hgr

theorem eg_rep_reduce {j : Finset α} (hj : j ∈ Zblocks L) : ∀ n : ℕ, ∀ C : Finset α,
    IsCycle L C → ((C ∩ j) \ D.P j).card = n →
      ∃ C', IsCycle L C' ∧ C' \ j = C \ j ∧ C' ∩ j ⊆ D.P j := by
  intro n
  induction n with
  | zero =>
    intro C hC hn
    refine ⟨C, hC, rfl, fun x hx => ?_⟩
    by_contra hxP
    have : x ∈ (C ∩ j) \ D.P j := Finset.mem_sdiff.2 ⟨hx, hxP⟩
    rw [Finset.card_eq_zero.1 hn] at this; simp at this
  | succ n ih =>
    intro C hC hn
    obtain ⟨z, hz⟩ : ((C ∩ j) \ D.P j).Nonempty := by rw [← Finset.card_pos]; omega
    rw [Finset.mem_sdiff, Finset.mem_inter] at hz
    obtain ⟨⟨hzC, hzj⟩, hzP⟩ := hz
    obtain ⟨r, hr, hzr⟩ := eg_rep_of_mem (D.blk j hj) hzj
    have hrP : r ∈ D.P j := by rw [eg_mem_P hL D]; exact hr
    have hrj : r ∈ j := eg_P_sub hL D hj hrP
    have hrz : r ≠ z := fun h => hzP (h ▸ hrP)
    have hcyc := eg_point_pair_cycle hL.clutter hL.binary (eg_P_ground hL D hj hrP) hrz hzr
    have hC2 := isCycle_symmDiff hC hcyc
    have heq : (symmDiff C {r, z} ∩ j) \ D.P j = ((C ∩ j) \ D.P j).erase z := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase, Finset.mem_symmDiff,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hxz : x = z
      · subst hxz; simp [hzC]
      · by_cases hxr : x = r
        · subst hxr; simp [hrP]
        · simp [hxz, hxr]
    have hn2 : ((symmDiff C {r, z} ∩ j) \ D.P j).card = n := by
      rw [heq, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨hzC, hzj⟩, hzP⟩),
        hn]; rfl
    obtain ⟨C', hC', h1, h2⟩ := ih _ hC2 hn2
    refine ⟨C', hC', ?_, h2⟩
    rw [h1]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hxj⟩
      · exact ⟨h.1, hxj⟩
      · rcases h.1 with rfl | rfl
        · exact absurd hrj hxj
        · exact absurd hzj hxj
    · rintro ⟨hx, hxj⟩
      refine ⟨Or.inl ⟨hx, ?_⟩, hxj⟩
      rintro (rfl | rfl)
      · exact hxj hrj
      · exact hxj hzj

theorem eg_rep_reduce' {j : Finset α} (hj : j ∈ Zblocks L) {C : Finset α} (hC : IsCycle L C) :
    ∃ C', IsCycle L C' ∧ C' \ j = C \ j ∧ C' ∩ j ⊆ D.P j :=
  eg_rep_reduce hL D hj _ C hC rfl

/-! ### The `V_i` -/

theorem eg_mem_V {Zi : Finset α} {x : α} : x ∈ D.V Zi ↔ ∃ k ∈ D.V1, D.vv Zi k = x := by
  simp [EgData.V]

theorem eg_V_ustar {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {x : α} (hx : x ∈ D.V Zi) :
    x ∈ Ustar L Zi := by
  obtain ⟨k, hk, rfl⟩ := (eg_mem_V hL D).1 hx; exact D.vv_ustar Zi hZi k hk

theorem eg_V_notZ {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {x : α} (hx : x ∈ D.V Zi) :
    x ∉ Zset L := eg_ustar_notZ (eg_V_ustar hL D hZi hx)

theorem eg_V_ground {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {x : α} (hx : x ∈ D.V Zi) :
    x ∈ ground L := eg_ustar_ground (eg_V_ustar hL D hZi hx)

theorem eg_V_disj {Zi Zj : Finset α} (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L)
    (hij : Zi ≠ Zj) : Disjoint (D.V Zi) (D.V Zj) :=
  Finset.disjoint_left.2 fun _ h1 h2 =>
    eg_ustar_ne hij (eg_V_ustar hL D hZi h1) (eg_V_ustar hL D hZj h2) rfl

theorem eg_V_disj_Z {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {S : Finset α} (hS : S ⊆ Zset L) :
    Disjoint (D.V Zi) S :=
  Finset.disjoint_left.2 fun _ h1 h2 => eg_V_notZ hL D hZi h1 (hS h2)

theorem eg_vv_Bk {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {k : α} (hk : k ∈ D.V1) :
    D.vv Zi k ∈ D.Bk k := (D.Bk_col k hk Zi hZi k hk).2 rfl

theorem eg_V_Bk {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {k : α} (hk : k ∈ D.V1) {x : α}
    (hx : x ∈ D.V Zi) (hxB : x ∈ D.Bk k) : x = D.vv Zi k := by
  obtain ⟨k', hk', rfl⟩ := (eg_mem_V hL D).1 hx
  rw [(D.Bk_col k hk Zi hZi k' hk').1 hxB]

theorem eg_vv_inj {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {k k' : α} (hk : k ∈ D.V1)
    (hk' : k' ∈ D.V1) (h : D.vv Zi k = D.vv Zi k') : k = k' := by
  have := eg_vv_Bk hL D hZi hk
  rw [h] at this
  exact ((D.Bk_col k hk Zi hZi k' hk').1 this).symm

theorem eg_V_card {Zi : Finset α} (hZi : Zi ∈ Zblocks L) : (D.V Zi).card = D.V1.card :=
  Finset.card_image_of_injOn fun _ hk _ hk' h => eg_vv_inj hL D hZi hk hk' h

theorem eg_vv_mem_V {Zi : Finset α} {k : α} (hk : k ∈ D.V1) : D.vv Zi k ∈ D.V Zi :=
  (eg_mem_V hL D).2 ⟨k, hk, rfl⟩

/-- Lemma W (from (5.23)). -/
theorem eg_lemW {Zi Zk : Finset α} (hZi : Zi ∈ Zblocks L) (hZk : Zk ∈ Zblocks L)
    (hik : Zi ≠ Zk) {B : Finset α} (hB : B ∈ mb L) (hBk : (B ∩ Zk).Nonempty)
    (hBi : Disjoint B Zi) {x : α} (hx : x ∈ D.V Zi) : x ∉ B := by
  intro hxB
  obtain ⟨k, hk, rfl⟩ := (eg_mem_V hL D).1 hx
  have := claim_5_23 L hL Zi Zk hZi hZk hik (D.vv Zi k) (D.vv Zk k) (D.vv_ustar Zi hZi k hk)
    (D.vv_ustar Zk hZk k hk) (D.vv_imp Zi hZi Zk hZk hik k hk) B hB hxB hBi
  obtain ⟨y, hy⟩ := hBk
  exact Finset.disjoint_left.1 this (Finset.mem_inter.1 hy).1 (Finset.mem_inter.1 hy).2

end C

end SeymourMFMC.Binary

-- ===== part D =====
namespace SeymourMFMC.Binary

variable {α : Type*} [DecidableEq α]

namespace EgData

variable {L : Finset (Finset α)} (D : EgData L)

/-- `{x_j, y_j} ∪ V_j`. -/
def Q (Zj : Finset α) : Finset α := D.P Zj ∪ D.V Zj

/-- `⋃_{j ∈ I} V_j`. -/
def VI (I : Finset (Finset α)) : Finset α := I.biUnion D.V

/-- Number of blocks of `I` met by `A`. -/
def mu (I : Finset (Finset α)) (A : Finset α) : ℕ := (I.filter (fun j => (A ∩ D.P j).Nonempty)).card

/-- `A` is a valid choice of `A_i` (Seymour p. 219). -/
def IsAi (I : Finset (Finset α)) (i : Finset α) (A : Finset α) : Prop :=
  A ∈ L ∧ A ⊆ D.R I ∪ D.V i ∧ ∀ A' ∈ L, A' ⊆ D.R I ∪ D.V i → D.mu I A ≤ D.mu I A'

end EgData

set_option linter.unusedSectionVars false

section D
variable {L : Finset (Finset α)} (hL : MinCE L) (D : EgData L)
include hL

theorem eg_inter_P_single {J : Finset (Finset α)} (hJ : J ⊆ Zblocks L) {k : Finset α}
    (hk : k ∈ Zblocks L) (hkJ : k ∉ J) {z : α} (hz : z ∈ D.P k) {C : Finset α}
    (hCs : C ⊆ D.R J ∪ {z}) (hzC : z ∈ C) : C ∩ D.P k = {z} := by
  ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hxk⟩
    rcases Finset.mem_union.1 (hCs hx) with h | h
    · exact absurd hxk (Finset.disjoint_left.1 (eg_R_disj_P hL D hJ hk hkJ) h)
    · exact Finset.mem_singleton.1 h
  · rintro rfl; exact ⟨hzC, hz⟩

theorem eg_inter_P_none {J : Finset (Finset α)} (hJ : J ⊆ Zblocks L) {k k' : Finset α}
    (hk : k ∈ Zblocks L) (hk' : k' ∈ Zblocks L) (hk'J : k' ∉ J) (hkk : k ≠ k') {z : α}
    (hz : z ∈ D.P k) {C : Finset α} (hCs : C ⊆ D.R J ∪ {z}) : C ∩ D.P k' = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [Finset.mem_inter] at hx
  rcases Finset.mem_union.1 (hCs hx.1) with h | h
  · exact Finset.disjoint_left.1 (eg_R_disj_P hL D hJ hk' hk'J) h hx.2
  · rw [Finset.mem_singleton.1 h] at hx
    exact Finset.disjoint_left.1 (eg_P_disj hL D hk hk' hkk) hz hx.2

theorem eg_R_mono {I J : Finset (Finset α)} (h : I ⊆ J) : D.R I ⊆ D.R J := by
  intro x hx; obtain ⟨j, hj, hxj⟩ := (eg_mem_R hL D).1 hx; exact (eg_mem_R hL D).2 ⟨j, h hj, hxj⟩

/-- Weight lemma: a cycle `C` with `z ∈ C ⊆ R J ∪ {z}` (`z` in a block outside `J`) has at
least two odd blocks in `J`. -/
theorem eg_weight {J : Finset (Finset α)} (hJ : J ⊆ Zblocks L) {k : Finset α}
    (hk : k ∈ Zblocks L) (hkJ : k ∉ J) {z : α} (hz : z ∈ D.P k) {C : Finset α}
    (hC : IsCycle L C) (hCs : C ⊆ D.R J ∪ {z}) (hzC : z ∈ C) {j0 : Finset α} (hj0 : j0 ∈ J)
    (hev : ∀ j ∈ J, j ≠ j0 → Even (C ∩ D.P j).card) : False := by
  have hJ' : insert k J ⊆ Zblocks L := Finset.insert_subset hk hJ
  have hCJ' : C ⊆ D.R (insert k J) := by
    intro x hx
    rcases Finset.mem_union.1 (hCs hx) with h | h
    · exact (eg_R_insert hL D).2 (Or.inr h)
    · rw [Finset.mem_singleton.1 h]; exact (eg_R_insert hL D).2 (Or.inl hz)
  have hCk : C ∩ D.P k = {z} := eg_inter_P_single hL D hJ hk hkJ hz hCs hzC
  have hoddk : Odd (C ∩ D.P k).card := by rw [hCk]; simp
  have hkj0 : k ≠ j0 := fun h => hkJ (h ▸ hj0)
  by_cases h0 : Odd (C ∩ D.P j0).card
  · refine eg_odd_two hL D hJ' hC hCJ' (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem hj0) hkj0 hoddk h0 fun j hj hjk hjj0 => ?_
    exact hev j ((Finset.mem_insert.1 hj).resolve_left hjk) hjj0
  · rw [Nat.not_odd_iff_even] at h0
    refine eg_odd_one hL D hJ' hC hCJ' (Finset.mem_insert_self _ _) hoddk fun j hj hjk => ?_
    have hjJ := (Finset.mem_insert.1 hj).resolve_left hjk
    by_cases hjj : j = j0
    · subst hjj; exact h0
    · exact hev j hjJ hjj

/-- (5.30) `s ≥ 3`. -/
theorem eg_530 {I : Finset (Finset α)} (hI : D.IsMax I) : 3 ≤ I.card := by
  by_contra hlt
  have hc2 : I.card = 2 := by have := hI.2.1; omega
  have hIs := hI.1.1
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc2
  have ha : a ∈ Zblocks L := hIs (by simp)
  have hb : b ∈ Zblocks L := hIs (by simp)
  have h4 := claim_5_17 L hL
  have hout : 2 ≤ (Zblocks L \ {a, b}).card := by
    have := Finset.le_card_sdiff {a, b} (Zblocks L)
    rw [Finset.card_pair hab] at this; omega
  obtain ⟨c, d, hcd, hcdsub⟩ : ∃ c d, c ≠ d ∧ ({c, d} : Finset (Finset α)) ⊆ Zblocks L \ {a, b} := by
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hout
    obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.1 hTc
    exact ⟨c, d, hcd, hT⟩
  have hc : c ∈ Zblocks L \ {a, b} := hcdsub (by simp)
  have hd : d ∈ Zblocks L \ {a, b} := hcdsub (by simp)
  rw [Finset.mem_sdiff] at hc hd
  -- cycles through `x_c` and `x_d`
  have hxc : D.px c ∈ D.P c := by rw [eg_mem_P hL D]; exact Or.inl rfl
  have hxd : D.px d ∈ D.P d := by rw [eg_mem_P hL D]; exact Or.inl rfl
  obtain ⟨C1, hC1, hC1s, hC1z⟩ := eg_badcyc hL D hI hc.1 hc.2 hxc
  obtain ⟨C2, hC2, hC2s, hC2z⟩ := eg_badcyc hL D hI hd.1 hd.2 hxd
  have hab' : ∀ C, IsCycle L C → ∀ k, k ∈ Zblocks L → k ∉ ({a, b} : Finset (Finset α)) →
      ∀ z ∈ D.P k, C ⊆ D.R {a, b} ∪ {z} → z ∈ C →
        Odd (C ∩ D.P a).card ∧ Odd (C ∩ D.P b).card := by
    intro C hC k hk hkI z hz hCs hzC
    constructor
    · by_contra h
      rw [Nat.not_odd_iff_even] at h
      refine eg_weight hL D hIs hk hkI hz hC hCs hzC (j0 := b) (by simp) fun j hj hjb => ?_
      have : j = a := by simp at hj; tauto
      subst this; exact h
    · by_contra h
      rw [Nat.not_odd_iff_even] at h
      refine eg_weight hL D hIs hk hkI hz hC hCs hzC (j0 := a) (by simp) fun j hj hja => ?_
      have : j = b := by simp at hj; tauto
      subst this; exact h
  obtain ⟨h1a, h1b⟩ := hab' C1 hC1 c hc.1 hc.2 _ hxc hC1s hC1z
  obtain ⟨h2a, h2b⟩ := hab' C2 hC2 d hd.1 hd.2 _ hxd hC2s hC2z
  set J : Finset (Finset α) := insert c (insert d {a, b})
  have hJ : J ⊆ Zblocks L := Finset.insert_subset hc.1 (Finset.insert_subset hd.1 hIs)
  have hS := isCycle_symmDiff hC1 hC2
  have hSJ : symmDiff C1 C2 ⊆ D.R J := by
    intro x hx
    have hsub : D.R {a, b} ⊆ D.R J := eg_R_mono hL D (by
      intro y hy; simp only [J, Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto)
    rw [Finset.mem_symmDiff] at hx
    rcases hx with ⟨h, _⟩ | ⟨h, _⟩
    · rcases Finset.mem_union.1 (hC1s h) with h' | h'
      · exact hsub h'
      · rw [Finset.mem_singleton.1 h']; exact eg_P_sub_R hL D (by simp [J]) hxc
    · rcases Finset.mem_union.1 (hC2s h) with h' | h'
      · exact hsub h'
      · rw [Finset.mem_singleton.1 h']; exact eg_P_sub_R hL D (by simp [J]) hxd
  have hc1 : C1 ∩ D.P c = {D.px c} := eg_inter_P_single hL D hIs hc.1 hc.2 hxc hC1s hC1z
  have hd2 : C2 ∩ D.P d = {D.px d} := eg_inter_P_single hL D hIs hd.1 hd.2 hxd hC2s hC2z
  have hc2' : C2 ∩ D.P c = ∅ :=
    eg_inter_P_none hL D hIs hd.1 hc.1 hc.2 (Ne.symm hcd) hxd hC2s
  have hd1 : C1 ∩ D.P d = ∅ := eg_inter_P_none hL D hIs hc.1 hd.1 hd.2 hcd hxc hC1s
  refine eg_odd_two hL D hJ hS hSJ (o1 := c) (o2 := d) (by simp [J]) (by simp [J]) hcd ?_ ?_ ?_
  · rw [Nat.odd_iff, eg_card_symmDiff_inter_mod, hc1, hc2']; simp
  · rw [Nat.odd_iff, eg_card_symmDiff_inter_mod, hd1, hd2]; simp
  · intro j hj hjc hjd
    have : j = a ∨ j = b := by simp [J] at hj; tauto
    rw [Nat.even_iff, eg_card_symmDiff_inter_mod]
    rcases this with rfl | rfl
    · rw [Nat.odd_iff] at h1a h2a; omega
    · rw [Nat.odd_iff] at h1b h2b; omega

/-! ### Covering and the members `A_i` -/

theorem eg_cov {I : Finset (Finset α)} (hI : D.IsMax I) {i : Finset α} (hi : i ∈ Zblocks L) :
    ∀ B ∈ blocker L, (B ∩ (D.R I ∪ D.V i)).Nonempty := by
  intro B hB
  by_cases hZ : (B ∩ Zset L).Nonempty
  · obtain ⟨z, hz⟩ := hZ
    rw [Finset.mem_inter] at hz
    obtain ⟨y, hy⟩ := eg_Nprime hL D hI hB hz.1 hz.2
    rw [Finset.mem_inter] at hy
    exact ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_union_left _ hy.2⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hZ
    obtain ⟨k, hk, hkB⟩ := D.cover B hB hZ
    exact ⟨D.vv i k, Finset.mem_inter.2 ⟨hkB i hi, Finset.mem_union_right _
      (eg_vv_mem_V hL D hk)⟩⟩

theorem eg_exists_Ai {I : Finset (Finset α)} (hI : D.IsMax I) {i : Finset α}
    (hi : i ∈ Zblocks L) : ∃ A, D.IsAi I i A := by
  classical
  obtain ⟨A0, hA0, hA0s⟩ := exists_mem_subset_of_meets_blocker L _ (eg_cov hL D hI hi)
  have hne : (L.filter (· ⊆ D.R I ∪ D.V i)).Nonempty :=
    ⟨A0, Finset.mem_filter.2 ⟨hA0, hA0s⟩⟩
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image _ (D.mu I) hne
  rw [Finset.mem_filter] at hA
  exact ⟨A, hA.1, hA.2, fun A' hA' hA's => hmin A' (Finset.mem_filter.2 ⟨hA', hA's⟩)⟩

theorem eg_vv_mem_of {A : Finset α} (hA : A ∈ L) {i : Finset α} (hi : i ∈ Zblocks L) {k : α}
    (hk : k ∈ D.V1) (h : ∀ y ∈ A, y ∈ D.Bk k → y = D.vv i k) : D.vv i k ∈ A := by
  obtain ⟨y, hy⟩ := blocker_meets (D.Bk_mem k hk) hA
  rw [Finset.mem_inter] at hy
  rw [← h y hy.1 hy.2]; exact hy.1

/-- (5.33) -/
theorem eg_V_sub {A : Finset α} (hA : A ∈ L) {i : Finset α} (hi : i ∈ Zblocks L)
    {S : Finset α} (hS : S ⊆ Zset L) (hAS : A ⊆ S ∪ D.V i) : D.V i ⊆ A := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := (eg_mem_V hL D).1 hx
  refine eg_vv_mem_of hL D hA hi hk fun y hy hyB => ?_
  rcases Finset.mem_union.1 (hAS hy) with h | h
  · exact absurd (hS h) (Finset.disjoint_left.1 (D.Bk_Z k hk) hyB)
  · exact eg_V_Bk hL D hi hk h hyB

theorem eg_Ai_V {I : Finset (Finset α)} (hI : D.IsMax I) {i A : Finset α}
    (hi : i ∈ Zblocks L) (hA : D.IsAi I i A) : D.V i ⊆ A :=
  eg_V_sub hL D hA.1 hi (eg_R_Z hL D hI.1.1) hA.2.1

theorem eg_mu_lt {I : Finset (Finset α)} {A A' : Finset α} {j : Finset α} (hj : j ∈ I)
    (hjA : (A ∩ D.P j).Nonempty)
    (h : ∀ j' ∈ I, (A' ∩ D.P j').Nonempty → j' ≠ j ∧ (A ∩ D.P j').Nonempty) :
    D.mu I A' < D.mu I A := by
  unfold EgData.mu
  have hsub : I.filter (fun j' => (A' ∩ D.P j').Nonempty) ⊆
      (I.filter (fun j' => (A ∩ D.P j').Nonempty)).erase j := by
    intro j' hj'
    rw [Finset.mem_filter] at hj'
    obtain ⟨h1, h2⟩ := h j' hj'.1 hj'.2
    exact Finset.mem_erase.2 ⟨h1, Finset.mem_filter.2 ⟨hj'.1, h2⟩⟩
  have hmem : j ∈ I.filter (fun j' => (A ∩ D.P j').Nonempty) := Finset.mem_filter.2 ⟨hj, hjA⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ < _ := Finset.card_erase_lt_of_mem hmem

theorem eg_odd_inter_of_cycle {A C : Finset α} (hA : A ∈ L) (hC : IsCycle L C) {B : Finset α}
    (hB : B ∈ blocker L) : (symmDiff A C ∩ B).Nonempty := by
  have h1 := hL.binary A hA B hB
  have h2 := hC.2 B hB
  have := eg_card_symmDiff_inter_mod A C B
  rw [← Finset.card_pos]
  rw [Nat.odd_iff] at h1; rw [Nat.even_iff] at h2
  omega

theorem eg_mb_disj {i : Finset α} (hi : i ∈ Zblocks L) {B : Finset α} (hB : B ∈ mb L)
    {x : α} (hx : x ∈ i) (hxB : x ∉ B) : Disjoint B i := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  intro hne
  exact hxB (eg_blk_mb hL hi hB hne hx)

/-- (5.34) -/
theorem eg_534 {I : Finset (Finset α)} (hI : D.IsMax I) (h3 : 3 ≤ I.card) {i A : Finset α}
    (hi : i ∈ I) (hA : D.IsAi I i A) {j : Finset α} (hj : j ∈ I) : ¬ D.P j ⊆ A := by
  intro hPj
  have hIs := hI.1.1
  -- Step 1: `A` meets no other block
  have hstep1 : ∀ m ∈ I, m ≠ j → A ∩ D.P m = ∅ := by
    intro m hm hmj
    by_contra hne
    rw [← ne_eq, ← Finset.nonempty_iff_ne_empty] at hne
    have hcyc := eg_P_cycle2 hL D (hIs hj) (hIs hm) (Ne.symm hmj)
    obtain ⟨A', hA', hA's⟩ := exists_mem_subset_of_meets_blocker L (symmDiff A (D.P j ∪ D.P m))
      fun B hB => by rw [Finset.inter_comm]; exact eg_odd_inter_of_cycle hL hA.1 hcyc hB
    have hTs : symmDiff A (D.P j ∪ D.P m) ⊆ D.R I ∪ D.V i := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩
      · exact hA.2.1 h
      · rcases Finset.mem_union.1 h with h' | h'
        · exact Finset.mem_union_left _ (eg_P_sub_R hL D hj h')
        · exact Finset.mem_union_left _ (eg_P_sub_R hL D hm h')
    have hlt := eg_mu_lt hL D hj (by
      obtain ⟨x, hx⟩ : (D.P j).Nonempty := by
        rw [← Finset.card_pos, eg_P_card hL D (hIs hj)]; omega
      exact ⟨x, Finset.mem_inter.2 ⟨hPj hx, hx⟩⟩) (A := A) (A' := A') fun j' hj' hne' => by
        obtain ⟨y, hy⟩ := hne'
        rw [Finset.mem_inter] at hy
        have hyT := hA's hy.1
        rw [Finset.mem_symmDiff] at hyT
        refine ⟨?_, ?_⟩
        · rintro rfl
          rcases hyT with ⟨h1, h2⟩ | ⟨_, h2⟩
          · exact h2 (Finset.mem_union_left _ hy.2)
          · exact h2 (hPj hy.2)
        · by_cases hj'm : j' = m
          · subst hj'm; exact hne
          · rcases hyT with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact ⟨y, Finset.mem_inter.2 ⟨h1, hy.2⟩⟩
            · exfalso
              rcases Finset.mem_union.1 h1 with h' | h'
              · have := eg_P_uniq hL D (hIs hj') (hIs hj) hy.2 h'
                subst this
                exact h2 (hPj hy.2)
              · exact hj'm (eg_P_uniq hL D (hIs hj') (hIs hm) hy.2 h')
    have := hA.2.2 A' hA' (hA's.trans hTs)
    omega
  -- Step 2: a third block `k`
  obtain ⟨k, hk⟩ : ((I.erase i).erase j).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_erase_of_mem hi
    have h2 := Finset.card_le_card (Finset.erase_subset j (I.erase i))
    have h3' : (I.erase i).card - 1 ≤ ((I.erase i).erase j).card := Finset.pred_card_le_card_erase
    omega
  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
  have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
  have hkI : k ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
  obtain ⟨B, hB, hxkB, hxiB⟩ := eg_sep hL (hIs hkI) (hIs hi) hki (D.px_mem k (hIs hkI))
    (D.px_mem i (hIs hi))
  have hBi : Disjoint B i := eg_mb_disj hL (hIs hi) hB (D.px_mem i (hIs hi)) hxiB
  have hkB : k ⊆ B := eg_blk_mb hL (hIs hkI) hB ⟨D.px k, Finset.mem_inter.2 ⟨hxkB,
    D.px_mem k (hIs hkI)⟩⟩
  have hBb : B ∈ blocker L := (mem_mb.1 hB).1
  have hodd := hL.binary A hA.1 B hBb
  have hAB : A ∩ B = D.P j ∩ B := by
    ext x; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxA, hxB⟩
      refine ⟨?_, hxB⟩
      rcases Finset.mem_union.1 (hA.2.1 hxA) with h | h
      · obtain ⟨m, hm, hxm⟩ := (eg_mem_R hL D).1 h
        by_cases hmj : m = j
        · subst hmj; exact hxm
        · have := hstep1 m hm hmj
          have hx' : x ∈ A ∩ D.P m := Finset.mem_inter.2 ⟨hxA, hxm⟩
          rw [this] at hx'; simp at hx'
      · exact absurd hxB (eg_lemW hL D (hIs hi) (hIs hkI) (Ne.symm hki) hB
          ⟨D.px k, Finset.mem_inter.2 ⟨hxkB, D.px_mem k (hIs hkI)⟩⟩ hBi h)
    · rintro ⟨hxP, hxB⟩; exact ⟨hPj hxP, hxB⟩
  have hev := (eg_P_cycle2 hL D (hIs hj) (hIs hkI) (Ne.symm hkj)).2 B hBb
  have hPkB : D.P k ⊆ B := (eg_P_sub hL D (hIs hkI)).trans hkB
  have hsplit : (D.P j ∪ D.P k) ∩ B = (D.P j ∩ B) ∪ D.P k := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hPkB]
  have hdisj : Disjoint (D.P j ∩ B) (D.P k) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (eg_P_disj hL D (hIs hj) (hIs hkI) (Ne.symm hkj))
  rw [hsplit, Finset.card_union_of_disjoint hdisj, eg_P_card hL D (hIs hkI)] at hev
  rw [hAB] at hodd
  rw [Nat.odd_iff] at hodd; rw [Nat.even_iff] at hev; omega

theorem eg_534_card {I : Finset (Finset α)} (hI : D.IsMax I) (h3 : 3 ≤ I.card) {i A : Finset α}
    (hi : i ∈ I) (hA : D.IsAi I i A) {j : Finset α} (hj : j ∈ I) : (A ∩ D.P j).card ≤ 1 := by
  by_contra h
  push Not at h
  have hle : (A ∩ D.P j).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (eg_P_card hL D (hI.1.1 hj)).le
  apply eg_534 hL D hI h3 hi hA hj
  have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : A ∩ D.P j ⊆ D.P j)
    (by rw [eg_P_card hL D (hI.1.1 hj)]; omega)
  rw [← this]; exact Finset.inter_subset_left

/-! ### Parity (5.31) -/

theorem eg_mem_Q_of_P {j j' : Finset α} (hj : j ∈ Zblocks L) (hj' : j' ∈ Zblocks L) {x : α}
    (hx : x ∈ D.P j) : x ∈ D.Q j' ↔ j' = j := by
  unfold EgData.Q
  constructor
  · intro h
    rcases Finset.mem_union.1 h with h' | h'
    · exact eg_P_uniq hL D hj' hj h' hx
    · exact absurd (eg_P_Z hL D hj hx) (eg_V_notZ hL D hj' h')
  · rintro rfl; exact Finset.mem_union_left _ hx

theorem eg_mem_Q_of_V {j j' : Finset α} (hj : j ∈ Zblocks L) (hj' : j' ∈ Zblocks L) {x : α}
    (hx : x ∈ D.V j) : x ∈ D.Q j' ↔ j' = j := by
  unfold EgData.Q
  constructor
  · intro h
    rcases Finset.mem_union.1 h with h' | h'
    · exact absurd (eg_P_Z hL D hj' h') (eg_V_notZ hL D hj hx)
    · by_contra hne
      exact Finset.disjoint_left.1 (eg_V_disj hL D hj' hj hne) h' hx
  · rintro rfl; exact Finset.mem_union_right _ hx

theorem eg_mem_VI {I : Finset (Finset α)} {x : α} : x ∈ D.VI I ↔ ∃ j ∈ I, x ∈ D.V j := by
  simp [EgData.VI]

/-- (5.31): every cycle inside `S = Z* ∪ V_1 ∪ … ∪ V_s` meets each `{x_j,y_j} ∪ V_j` evenly. -/
theorem eg_CS_aux {I : Finset (Finset α)} (hI : D.Valid I) {b0 : Finset α} (hb0 : b0 ∈ I) :
    ∀ n : ℕ, ∀ C : Finset α, IsCycle L C → C ⊆ D.R I ∪ D.VI I →
      (C ∩ D.VI (I.erase b0)).card = n → ∀ j ∈ I, Even (C ∩ D.Q j).card := by
  have hIs := hI.1
  intro n
  induction n with
  | zero =>
    intro C hC hCs hn j hj
    have hW : C ∩ D.VI (I.erase b0) = ∅ := Finset.card_eq_zero.1 hn
    -- no `v_{b0,k}` in `C`
    have hnb : ∀ k ∈ D.V1, D.vv b0 k ∉ C := by
      intro k hk hvC
      have hev := hC.2 _ (D.Bk_mem k hk)
      obtain ⟨g, hgC, hgB, hgne⟩ := eg_even_other hev hvC (eg_vv_Bk hL D (hIs hb0) hk)
      rcases Finset.mem_union.1 (hCs hgC) with h | h
      · exact Finset.disjoint_left.1 (D.Bk_Z k hk) hgB (eg_R_Z hL D hIs h)
      · obtain ⟨m, hm, hgm⟩ := (eg_mem_VI hL D).1 h
        by_cases hmb : m = b0
        · subst hmb; exact hgne (eg_V_Bk hL D (hIs hm) hk hgm hgB)
        · have : g ∈ C ∩ D.VI (I.erase b0) :=
            Finset.mem_inter.2 ⟨hgC, (eg_mem_VI hL D).2 ⟨m, Finset.mem_erase.2 ⟨hmb, hm⟩, hgm⟩⟩
          rw [hW] at this; simp at this
    have hCR : C ⊆ D.R I := by
      intro x hx
      rcases Finset.mem_union.1 (hCs hx) with h | h
      · exact h
      · exfalso
        obtain ⟨m, hm, hxm⟩ := (eg_mem_VI hL D).1 h
        by_cases hmb : m = b0
        · subst hmb
          obtain ⟨k, hk, rfl⟩ := (eg_mem_V hL D).1 hxm
          exact hnb k hk hx
        · have : x ∈ C ∩ D.VI (I.erase b0) :=
            Finset.mem_inter.2 ⟨hx, (eg_mem_VI hL D).2 ⟨m, Finset.mem_erase.2 ⟨hmb, hm⟩, hxm⟩⟩
          rw [hW] at this; simp at this
    have : C ∩ D.Q j = C ∩ D.P j := by
      unfold EgData.Q
      rw [Finset.inter_union_distrib_left]
      have : C ∩ D.V j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_inter] at hx
        exact eg_V_notZ hL D (hIs hj) hx.2 (eg_R_Z hL D hIs (hCR hx.1))
      rw [this, Finset.union_empty]
    rw [this]; exact hI.2 C hCR hC j hj
  | succ n ih =>
    intro C hC hCs hn j hj
    obtain ⟨w, hw⟩ : (C ∩ D.VI (I.erase b0)).Nonempty := by rw [← Finset.card_pos]; omega
    rw [Finset.mem_inter] at hw
    obtain ⟨m, hm, hwm⟩ := (eg_mem_VI hL D).1 hw.2
    have hmb : m ≠ b0 := Finset.ne_of_mem_erase hm
    have hmI : m ∈ I := Finset.mem_of_mem_erase hm
    obtain ⟨k, hk, rfl⟩ := (eg_mem_V hL D).1 hwm
    obtain ⟨a, ha, c, hc, hT⟩ := D.vv_cyc m (hIs hmI) b0 (hIs hb0) hmb k hk
    have haP : a ∈ D.P m := by rw [eg_mem_P hL D]; exact ha
    have hcP : c ∈ D.P b0 := by rw [eg_mem_P hL D]; exact hc
    set v := D.vv m k
    set w0 := D.vv b0 k
    have hvV : v ∈ D.V m := eg_vv_mem_V hL D hk
    have hw0V : w0 ∈ D.V b0 := eg_vv_mem_V hL D hk
    set T : Finset α := {a, v, c, w0}
    have hC2 := isCycle_symmDiff hC hT
    have hTs : T ⊆ D.R I ∪ D.VI I := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (eg_P_sub_R hL D hmI haP)
      · exact Finset.mem_union_right _ ((eg_mem_VI hL D).2 ⟨m, hmI, hvV⟩)
      · exact Finset.mem_union_left _ (eg_P_sub_R hL D hb0 hcP)
      · exact Finset.mem_union_right _ ((eg_mem_VI hL D).2 ⟨b0, hb0, hw0V⟩)
    have hC2s : symmDiff C T ⊆ D.R I ∪ D.VI I := by
      intro x hx; rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩
      exacts [hCs h, hTs h]
    -- `T ∩ W = {v}`
    have hTW : ∀ x ∈ T, x ∈ D.VI (I.erase b0) ↔ x = v := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      constructor
      · intro hxW
        obtain ⟨m', hm', hxm'⟩ := (eg_mem_VI hL D).1 hxW
        have hm'I := Finset.mem_of_mem_erase hm'
        rcases hx with rfl | rfl | rfl | rfl
        · exact absurd (eg_P_Z hL D (hIs hmI) haP) (eg_V_notZ hL D (hIs hm'I) hxm')
        · rfl
        · exact absurd (eg_P_Z hL D (hIs hb0) hcP) (eg_V_notZ hL D (hIs hm'I) hxm')
        · exfalso
          have hm'b : m' ≠ b0 := Finset.ne_of_mem_erase hm'
          exact Finset.disjoint_left.1 (eg_V_disj hL D (hIs hm'I) (hIs hb0) hm'b) hxm' hw0V
      · rintro rfl; exact (eg_mem_VI hL D).2 ⟨m, hm, hvV⟩
    have hn2 : (symmDiff C T ∩ D.VI (I.erase b0)).card = n := by
      have : symmDiff C T ∩ D.VI (I.erase b0) = (C ∩ D.VI (I.erase b0)).erase v := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_erase]
        constructor
        · rintro ⟨h | h, hxW⟩
          · refine ⟨fun hxv => h.2 ?_, h.1, hxW⟩
            rw [hxv]; simp [T]
          · exact absurd hxW (fun hW' => h.2 (((hTW x h.1).1 hW') ▸ hw.1))
        · rintro ⟨hxv, hxC, hxW⟩
          exact ⟨Or.inl ⟨hxC, fun hxT => hxv ((hTW x hxT).1 hxW)⟩, hxW⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_inter.2 hw), hn]; rfl
    have hev2 := ih (symmDiff C T) hC2 hC2s hn2 j hj
    -- `T ∩ Q j` is even
    have hTQ : Even (T ∩ D.Q j).card := by
      have hj' := hIs hj
      have haQ := eg_mem_Q_of_P hL D (hIs hmI) hj' haP
      have hvQ := eg_mem_Q_of_V hL D (hIs hmI) hj' hvV
      have hcQ := eg_mem_Q_of_P hL D (hIs hb0) hj' hcP
      have hw0Q := eg_mem_Q_of_V hL D (hIs hb0) hj' hw0V
      have hav : a ≠ v := fun h => eg_V_notZ hL D (hIs hmI) hvV (h ▸ eg_P_Z hL D (hIs hmI) haP)
      have hcw : c ≠ w0 := fun h => eg_V_notZ hL D (hIs hb0) hw0V (h ▸ eg_P_Z hL D (hIs hb0) hcP)
      by_cases hjm : j = m
      · have : T ∩ D.Q j = {a, v} := by
          ext x; simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h | h | h | h, hxQ⟩
            · exact Or.inl h
            · exact Or.inr h
            · subst h; exact absurd (hjm.symm.trans (hcQ.1 hxQ)) hmb
            · subst h; exact absurd (hjm.symm.trans (hw0Q.1 hxQ)) hmb
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, haQ.2 hjm⟩
            · exact ⟨Or.inr (Or.inl rfl), hvQ.2 hjm⟩
        rw [this, Finset.card_pair hav]; decide
      by_cases hjb : j = b0
      · have : T ∩ D.Q j = {c, w0} := by
          ext x; simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h | h | h | h, hxQ⟩
            · subst h; exact absurd (haQ.1 hxQ) hjm
            · subst h; exact absurd (hvQ.1 hxQ) hjm
            · exact Or.inl h
            · exact Or.inr h
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hcQ.2 hjb⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hw0Q.2 hjb⟩
        rw [this, Finset.card_pair hcw]; decide
      · have : T ∩ D.Q j = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with ⟨h | h | h | h, hxQ⟩ <;> subst h
          · exact hjm (haQ.1 hxQ)
          · exact hjm (hvQ.1 hxQ)
          · exact hjb (hcQ.1 hxQ)
          · exact hjb (hw0Q.1 hxQ)
        rw [this]; simp
    have := eg_card_symmDiff_inter_mod C T (D.Q j)
    rw [Nat.even_iff] at hev2 hTQ ⊢; omega

theorem eg_CS {I : Finset (Finset α)} (hI : D.Valid I) (hne : I.Nonempty) {C : Finset α}
    (hC : IsCycle L C) (hCs : C ⊆ D.R I ∪ D.VI I) : ∀ j ∈ I, Even (C ∩ D.Q j).card := by
  obtain ⟨b0, hb0⟩ := hne
  exact eg_CS_aux hL D hI hb0 _ C hC hCs rfl

/-- Parity invariance (second half of (5.31)). -/
theorem eg_PI {I : Finset (Finset α)} (hI : D.Valid I) (hne : I.Nonempty) {A A' : Finset α}
    (hA : A ∈ L) (hA' : A' ∈ L) (hAs : A ⊆ D.R I ∪ D.VI I) (hA's : A' ⊆ D.R I ∪ D.VI I)
    {j : Finset α} (hj : j ∈ I) : (A ∩ D.Q j).card % 2 = (A' ∩ D.Q j).card % 2 := by
  have hcyc := eg_symmDiff_mem_isCycle hL.binary hA hA'
  have hs : symmDiff A A' ⊆ D.R I ∪ D.VI I := by
    intro x hx; rw [Finset.mem_symmDiff] at hx
    rcases hx with ⟨h, _⟩ | ⟨h, _⟩
    exacts [hAs h, hA's h]
  have := eg_CS hL D hI hne hcyc hs j hj
  have h2 := eg_card_symmDiff_inter_mod A A' (D.Q j)
  rw [Nat.even_iff] at this; omega

theorem eg_V_sub_VI {I : Finset (Finset α)} {i : Finset α} (hi : i ∈ I) : D.V i ⊆ D.VI I :=
  fun _ hx => (eg_mem_VI hL D).2 ⟨i, hi, hx⟩

theorem eg_Ai_sub_S {I : Finset (Finset α)} {i A : Finset α} (hi : i ∈ I) (hA : D.IsAi I i A) :
    A ⊆ D.R I ∪ D.VI I := by
  intro x hx
  rcases Finset.mem_union.1 (hA.2.1 hx) with h | h
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (eg_V_sub_VI hL D hi h)

/-- For `j ≠ i`, `A_i ∩ ({x_j,y_j} ∪ V_j) = A_i ∩ {x_j,y_j}`. -/
theorem eg_Ai_Q {I : Finset (Finset α)} (hI : D.IsMax I) {i A : Finset α} (hi : i ∈ I)
    (hA : D.IsAi I i A) {j : Finset α} (hj : j ∈ I) (hji : j ≠ i) :
    A ∩ D.Q j = A ∩ D.P j := by
  have hIs := hI.1.1
  unfold EgData.Q
  rw [Finset.inter_union_distrib_left]
  have : A ∩ D.V j = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter] at hx
    rcases Finset.mem_union.1 (hA.2.1 hx.1) with h | h
    · exact eg_V_notZ hL D (hIs hj) hx.2 (eg_R_Z hL D hIs h)
    · exact Finset.disjoint_left.1 (eg_V_disj hL D (hIs hi) (hIs hj) (Ne.symm hji)) h hx.2
  rw [this, Finset.union_empty]

/-- (5.36) -/
theorem eg_536 {I : Finset (Finset α)} (hI : D.IsMax I) {i A : Finset α} (hi : i ∈ I)
    (hA : D.IsAi I i A) : ∃ j ∈ I, j ≠ i ∧ (A ∩ D.P j).Nonempty := by
  have hIs := hI.1.1
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj⟩ : (I.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; have := hI.2.1; omega
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hjI : j ∈ I := Finset.mem_of_mem_erase hj
  obtain ⟨B, hB, hxjB, hxiB⟩ := eg_sep hL (hIs hjI) (hIs hi) hji (D.px_mem j (hIs hjI))
    (D.px_mem i (hIs hi))
  have hBi : Disjoint B i := eg_mb_disj hL (hIs hi) hB (D.px_mem i (hIs hi)) hxiB
  obtain ⟨x, hx⟩ := blocker_meets (mem_mb.1 hB).1 hA.1
  rw [Finset.mem_inter] at hx
  rcases Finset.mem_union.1 (hA.2.1 hx.1) with h | h
  · obtain ⟨m, hm, hxm⟩ := (eg_mem_R hL D).1 h
    by_cases hmi : m = i
    · subst hmi
      exact Finset.disjoint_left.1 hBi hx.2 (eg_P_sub hL D (hIs hm) hxm)
    · have := hcon m hm hmi
      have hx' : x ∈ A ∩ D.P m := Finset.mem_inter.2 ⟨hx.1, hxm⟩
      rw [this] at hx'; simp at hx'
  · exact eg_lemW hL D (hIs hi) (hIs hjI) (Ne.symm hji) hB
      ⟨D.px j, Finset.mem_inter.2 ⟨hxjB, D.px_mem j (hIs hjI)⟩⟩ hBi h hx.2

end D

end SeymourMFMC.Binary

-- ===== part E =====
namespace SeymourMFMC.Binary

variable {α : Type*} [DecidableEq α]

theorem eg_sub_pair_cycle {M : Finset (Finset α)} (hM : IsClutter M) {a b : α}
    (ha : a ∈ ground M) (hb : b ∈ ground M) (hn : ¬ IsCycle M {a, b}) {C : Finset α}
    (hC : C ⊆ {a, b}) (hcyc : IsCycle M C) : C = ∅ := by
  by_cases hea : a ∈ C <;> by_cases heb : b ∈ C
  · exact absurd (by
      convert hcyc using 1
      exact (Finset.Subset.antisymm hC (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [hea, heb])).symm) hn
  · have : C = {a} := by
      ext x; constructor
      · intro hx; have := hC hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · simp
        · exact absurd hx heb
      · intro hx; rw [Finset.mem_singleton.1 hx]; exact hea
    rw [this] at hcyc; exact absurd hcyc (eg_singleton_not_cycle hM ha)
  · have : C = {b} := by
      ext x; constructor
      · intro hx; have := hC hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd hx hea
        · simp
      · intro hx; rw [Finset.mem_singleton.1 hx]; exact heb
    rw [this] at hcyc; exact absurd hcyc (eg_singleton_not_cycle hM hb)
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx; have := hC hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    exacts [hea hx, heb hx]

theorem eg_Q6 {M : Finset (Finset α)} (hM : IsClutter M) (hbin : IsBinary M)
    (e0 f0 e1 f1 e2 f2 : α) (hd : [e0, f0, e1, f1, e2, f2].Nodup)
    (hg : ({e0, f0, e1, f1, e2, f2} : Finset α) ⊆ ground M)
    (h01 : IsCycle M {e0, f0, e1, f1}) (h02 : IsCycle M {e0, f0, e2, f2})
    (hp1 : ∀ C ⊆ ({e0, f0, e1, f1, e2, f2} : Finset α), IsCycle M C → (e1 ∈ C ↔ f1 ∈ C))
    (hp2 : ∀ C ⊆ ({e0, f0, e1, f1, e2, f2} : Finset α), IsCycle M C → (e2 ∈ C ↔ f2 ∈ C))
    (hn0 : ¬ IsCycle M {e0, f0})
    {A : Finset α} (hA : A ∈ M)
    (hm0 : (e0 ∈ A ∧ f0 ∉ A) ∨ (f0 ∈ A ∧ e0 ∉ A))
    (hm1 : (e1 ∈ A ∧ f1 ∉ A) ∨ (f1 ∈ A ∧ e1 ∉ A))
    (hm2 : (e2 ∈ A ∧ f2 ∉ A) ∨ (f2 ∈ A ∧ e2 ∉ A))
    (hmin : ∀ A' ∈ M, A' ⊆ A ∪ {e0, f0, e1, f1, e2, f2} →
      A' \ {e0, f0, e1, f1, e2, f2} = A \ {e0, f0, e1, f1, e2, f2}) : HasQ6Minor M := by
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at hd'
  set X : Finset α := {e0, f0, e1, f1, e2, f2} with hX
  have hgr : ∀ x ∈ X, x ∈ ground M := fun x hx => hg hx
  have g0 : e0 ∈ ground M := hgr _ (by simp [X])
  have g0' : f0 ∈ ground M := hgr _ (by simp [X])
  have g1 : e1 ∈ ground M := hgr _ (by simp [X])
  have g1' : f1 ∈ ground M := hgr _ (by simp [X])
  have g2 : e2 ∈ ground M := hgr _ (by simp [X])
  have g2' : f2 ∈ ground M := hgr _ (by simp [X])
  have h12 : IsCycle M {e1, f1, e2, f2} := eg_symmDiff_cycle_eq h01 h02 fun x => by
    simp only [Finset.mem_insert, Finset.mem_singleton]; grind
  -- classification of the cycles inside `X`
  have hclass : ∀ C ⊆ X, IsCycle M C →
      C = ∅ ∨ C = {e0, f0, e1, f1} ∨ C = {e0, f0, e2, f2} ∨ C = {e1, f1, e2, f2} := by
    intro C hCX hC
    have q1 := hp1 C hCX hC
    have q2 := hp2 C hCX hC
    have hmemX : ∀ x ∈ C, x = e0 ∨ x = f0 ∨ x = e1 ∨ x = f1 ∨ x = e2 ∨ x = f2 := by
      intro x hx; have := hCX hx; simpa [X] using this
    by_cases c1 : e1 ∈ C <;> by_cases c2 : e2 ∈ C
    · have hS := isCycle_symmDiff hC h12
      have := eg_sub_pair_cycle hM g0 g0' hn0 (C := symmDiff C {e1, f1, e2, f2}) (by
        intro x hx
        rw [Finset.mem_symmDiff] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · have := hmemX x hx1; grind
        · grind) hS
      right; right; right
      exact symmDiff_eq_bot.1 this
    · have hS := isCycle_symmDiff hC h01
      have := eg_sub_pair_cycle hM g0 g0' hn0 (C := symmDiff C {e0, f0, e1, f1}) (by
        intro x hx
        rw [Finset.mem_symmDiff] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · have := hmemX x hx1; grind
        · grind) hS
      right; left
      exact symmDiff_eq_bot.1 this
    · have hS := isCycle_symmDiff hC h02
      have := eg_sub_pair_cycle hM g0 g0' hn0 (C := symmDiff C {e0, f0, e2, f2}) (by
        intro x hx
        rw [Finset.mem_symmDiff] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · have := hmemX x hx1; grind
        · grind) hS
      right; right; left
      exact symmDiff_eq_bot.1 this
    · left
      exact eg_sub_pair_cycle hM g0 g0' hn0 (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have := hmemX x hx; grind) hC
  have hsubX01 : ({e0, f0, e1, f1} : Finset α) ⊆ X := by intro x; simp [X]; grind
  have hsubX02 : ({e0, f0, e2, f2} : Finset α) ⊆ X := by intro x; simp [X]; grind
  have hsubX12 : ({e1, f1, e2, f2} : Finset α) ⊆ X := by intro x; simp [X]; grind
  have hcircOf : ∀ Q : Finset α, Q ⊆ X → IsCycle M Q → Q.Nonempty →
      (∀ Q' : Finset α, (Q' = {e0, f0, e1, f1} ∨ Q' = {e0, f0, e2, f2} ∨
        Q' = {e1, f1, e2, f2}) → Q' ⊆ Q → Q' = Q) → IsCircuit M Q := by
    intro Q hQX hQ hQne hQ'
    refine ⟨hQne, hQ, fun C' hC' hne hcyc => ?_⟩
    rw [Finset.mem_ssubsets] at hC'
    rcases hclass C' (hC'.1.trans hQX) hcyc with h | h | h | h
    · rw [h] at hne; simp at hne
    · exact hC'.ne (hQ' C' (Or.inl h) hC'.1)
    · exact hC'.ne (hQ' C' (Or.inr (Or.inl h)) hC'.1)
    · exact hC'.ne (hQ' C' (Or.inr (Or.inr h)) hC'.1)
  have c01 : IsCircuit M {e0, f0, e1, f1} := hcircOf _ hsubX01 h01 (by simp) (by
    intro Q' hQ' hsub
    rcases hQ' with rfl | rfl | rfl
    · rfl
    · exfalso; have := hsub (by simp : e2 ∈ ({e0, f0, e2, f2} : Finset α)); simp at this; grind
    · exfalso; have := hsub (by simp : e2 ∈ ({e1, f1, e2, f2} : Finset α)); simp at this; grind)
  have c02 : IsCircuit M {e0, f0, e2, f2} := hcircOf _ hsubX02 h02 (by simp) (by
    intro Q' hQ' hsub
    rcases hQ' with rfl | rfl | rfl
    · exfalso; have := hsub (by simp : e1 ∈ ({e0, f0, e1, f1} : Finset α)); simp at this; grind
    · rfl
    · exfalso; have := hsub (by simp : e1 ∈ ({e1, f1, e2, f2} : Finset α)); simp at this; grind)
  have c12 : IsCircuit M {e1, f1, e2, f2} := hcircOf _ hsubX12 h12 (by simp) (by
    intro Q' hQ' hsub
    rcases hQ' with rfl | rfl | rfl
    · exfalso; have := hsub (by simp : e0 ∈ ({e0, f0, e1, f1} : Finset α)); simp at this; grind
    · exfalso; have := hsub (by simp : e0 ∈ ({e0, f0, e2, f2} : Finset α)); simp at this; grind
    · rfl)
  -- the Fin 3 configuration
  have hXe : Finset.univ.image (![e0, e1, e2] : Fin 3 → α) ∪
      Finset.univ.image (![f0, f1, f2] : Fin 3 → α) = X := by
    rw [hX]; ext a; simp [Fin.exists_fin_succ]; grind
  have hXl : X = [e0, f0, e1, f1, e2, f2].toFinset := by rw [hX]; ext a; simp
  refine Q6_minor_of_configuration M hM hbin ![e0, e1, e2] ![f0, f1, f2] A hA ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hXe, hXl, List.toFinset_card_of_nodup hd]; rfl
  · rw [hXe]; exact hg
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp
    · exact c01
    · exact c02
    · exact c12
  · intro C hC hcirc
    rw [hXe] at hC
    rcases hclass C hC hcirc.2.1 with h | h | h | h
    · rw [h] at hcirc; exact absurd hcirc.1 (by simp)
    · exact ⟨0, 1, by decide, by simp [h]⟩
    · exact ⟨0, 2, by decide, by simp [h]⟩
    · exact ⟨1, 2, by decide, by simp [h]⟩
  · intro i
    fin_cases i <;> simp
    · exact hm0
    · exact hm1
    · exact hm2
  · rw [hXe]; exact hmin


/-! ### Lifting parallel pairs of a contraction -/

theorem eg_cycle_contr {L : Finset (Finset α)} {Z C : Finset α} (hC : IsCycle L C)
    (hg : C \ Z ⊆ ground (contraction L Z)) : IsCycle (contraction L Z) (C \ Z) := by
  refine ⟨hg, fun B hB => ?_⟩
  rw [mem_blocker_contraction] at hB
  have : (C \ Z) ∩ B = C ∩ B := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, fun h => Finset.disjoint_left.1 hB.2 h3 h⟩, h3⟩
  rw [this]; exact hC.2 B hB.1

theorem eg_lift {L : Finset (Finset α)} (hbin : IsBinary L) (Z : Finset α) {u w : α}
    (huw : u ≠ w) (hu : u ∈ ground (contraction L Z))
    (hpar : ∀ B ∈ blocker (contraction L Z), (u ∈ B ↔ w ∈ B)) :
    ∃ D, IsCycle L D ∧ D \ Z = {u, w} := by
  set L1 := contraction L Z
  have hcl := contraction_isClutter L Z
  obtain ⟨A, hA, huA⟩ := mem_ground.1 hu
  have hwA : w ∉ A := by
    intro hwA
    obtain ⟨A'', hA'', hsub⟩ := exists_mem_subset_of_meets_blocker L1 (A.erase w) fun B hB => by
      obtain ⟨y, hy⟩ := blocker_meets hB hA
      rw [Finset.mem_inter] at hy
      by_cases hyw : y = w
      · subst hyw
        exact ⟨u, Finset.mem_inter.2 ⟨(hpar B hB).2 hy.2, Finset.mem_erase.2 ⟨huw, huA⟩⟩⟩
      · exact ⟨y, Finset.mem_inter.2 ⟨hy.2, Finset.mem_erase.2 ⟨hyw, hy.1⟩⟩⟩
    have := hcl A'' hA'' A hA (hsub.trans (Finset.erase_subset _ _))
    subst this
    exact (Finset.notMem_erase w A'') (hsub hwA)
  obtain ⟨A'', hA'', hsub⟩ := exists_mem_subset_of_meets_blocker L1 (insert w (A.erase u))
    fun B hB => by
      obtain ⟨y, hy⟩ := blocker_meets hB hA
      rw [Finset.mem_inter] at hy
      by_cases hyu : y = u
      · subst hyu
        exact ⟨w, Finset.mem_inter.2 ⟨(hpar B hB).1 hy.2, Finset.mem_insert_self _ _⟩⟩
      · exact ⟨y, Finset.mem_inter.2 ⟨hy.2, Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨hyu, hy.1⟩)⟩⟩
  have hwA'' : w ∈ A'' := by
    by_contra hw
    have hs : A'' ⊆ A := fun x hx => by
      rcases Finset.mem_insert.1 (hsub hx) with h | h
      · exact absurd (h ▸ hx) hw
      · exact Finset.mem_of_mem_erase h
    have := hcl A'' hA'' A hA hs
    subst this
    rcases Finset.mem_insert.1 (hsub huA) with h | h
    · exact huw h
    · exact Finset.notMem_erase u A'' h
  have hAu : A.erase u ⊆ A'' := by
    obtain ⟨M0, hM0, hM0s⟩ := exists_mem_subset_of_meets_blocker L1 (insert u (A''.erase w))
      fun B hB => by
        obtain ⟨y, hy⟩ := blocker_meets hB hA''
        rw [Finset.mem_inter] at hy
        by_cases hyw : y = w
        · subst hyw
          exact ⟨u, Finset.mem_inter.2 ⟨(hpar B hB).2 hy.2, Finset.mem_insert_self _ _⟩⟩
        · exact ⟨y, Finset.mem_inter.2 ⟨hy.2, Finset.mem_insert_of_mem
            (Finset.mem_erase.2 ⟨hyw, hy.1⟩)⟩⟩
    have hSA : insert u (A''.erase w) ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]; exact huA
      · rcases Finset.mem_insert.1 (hsub (Finset.mem_of_mem_erase h)) with h' | h'
        · exact absurd h' (Finset.ne_of_mem_erase h)
        · exact Finset.mem_of_mem_erase h'
    have := hcl M0 hM0 A hA (hM0s.trans hSA)
    subst this
    intro x hx
    rcases Finset.mem_insert.1 (hM0s (Finset.mem_of_mem_erase hx)) with h | h
    · exact absurd h (Finset.ne_of_mem_erase hx)
    · exact Finset.mem_of_mem_erase h
  have hsd : symmDiff A A'' = {u, w} := by
    ext x
    rw [Finset.mem_symmDiff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · by_contra hx; push Not at hx
        exact h2 (hAu (Finset.mem_erase.2 ⟨hx.1, h1⟩))
      · rcases Finset.mem_insert.1 (hsub h1) with h | h
        · exact Or.inr h
        · exact absurd (Finset.mem_of_mem_erase h) h2
    · rintro (rfl | rfl)
      · left; refine ⟨huA, fun h => ?_⟩
        rcases Finset.mem_insert.1 (hsub h) with h' | h'
        · exact huw h'
        · exact Finset.notMem_erase x A h'
      · right; exact ⟨hwA'', hwA⟩
  obtain ⟨⟨A₀, hA₀, rfl⟩, _⟩ := mem_contraction.1 hA
  obtain ⟨⟨A₁, hA₁, rfl⟩, _⟩ := mem_contraction.1 hA''
  refine ⟨symmDiff A₀ A₁, eg_symmDiff_mem_isCycle hbin hA₀ hA₁, ?_⟩
  rw [← hsd]
  ext x; simp only [Finset.mem_sdiff, Finset.mem_symmDiff]; tauto

theorem eg_hasQ6_contr {L : Finset (Finset α)} {Z : Finset α}
    (h : HasQ6Minor (contraction L Z)) : HasQ6Minor L := by
  obtain ⟨L', hmin, f, hf⟩ := h
  exact ⟨L', Relation.ReflTransGen.head ⟨Z, Or.inr rfl⟩ hmin, f, hf⟩

end SeymourMFMC.Binary

-- ===== part G =====
namespace SeymourMFMC.Binary

variable {α : Type*} [DecidableEq α]

set_option linter.unusedSectionVars false

theorem eg_perm1 (a b c d : α) : ({a, b, c, d} : Finset α) = {c, a, b, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem eg_perm2 (a b c d : α) : ({a, b, c, d} : Finset α) = {b, a, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem eg_sub6 (a b c d e f : α) :
    ({a, b, e, f, c, d} : Finset α) ⊆ {a, b, c, d, e, f} := by
  intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

section G
variable {L : Finset (Finset α)} (hL : MinCE L) (D : EgData L)
include hL

theorem eg_P_ne {j j' : Finset α} (hj : j ∈ Zblocks L) (hj' : j' ∈ Zblocks L) (h : j ≠ j')
    {x y : α} (hx : x ∈ D.P j) (hy : y ∈ D.P j') : x ≠ y := fun hxy =>
  h (eg_P_uniq hL D hj hj' hx (hxy ▸ hy))

theorem eg_pxP {j : Finset α} : D.px j ∈ D.P j := by rw [eg_mem_P hL D]; exact Or.inl rfl

theorem eg_pyP {j : Finset α} : D.py j ∈ D.P j := by rw [eg_mem_P hL D]; exact Or.inr rfl

theorem eg_P_not_cycle {j : Finset α} (hj : j ∈ Zblocks L) : ¬ IsCycle L {D.px j, D.py j} :=
  fun h => D.py_np j hj (eg_pair_cycle_point hL.clutter hL.binary (eg_px_ne hL D hj) h)

theorem eg_one_of_card {A : Finset α} {j : Finset α} (hj : j ∈ Zblocks L)
    (hne : (A ∩ D.P j).Nonempty) (hle : (A ∩ D.P j).card ≤ 1) :
    (D.px j ∈ A ∧ D.py j ∉ A) ∨ (D.py j ∈ A ∧ D.px j ∉ A) := by
  have h1 : (A ∩ D.P j).card = 1 := by have := Finset.card_pos.2 hne; omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1
  have hmem : ∀ x ∈ D.P j, (x ∈ A ↔ x = z) := fun x hx => by
    constructor
    · intro hxA
      have : x ∈ A ∩ D.P j := Finset.mem_inter.2 ⟨hxA, hx⟩
      rw [hz] at this; exact Finset.mem_singleton.1 this
    · rintro rfl
      exact (Finset.mem_inter.1 (hz ▸ Finset.mem_singleton_self x : x ∈ A ∩ D.P j)).1
  have hzP : z ∈ D.P j := (Finset.mem_inter.1 (hz ▸ Finset.mem_singleton_self z)).2
  have hne' := eg_px_ne hL D hj
  rw [hmem _ (eg_pxP hL D), hmem _ (eg_pyP hL D)]
  rcases (eg_mem_P hL D).1 hzP with rfl | rfl
  · left; exact ⟨rfl, fun h => hne' h.symm⟩
  · right; exact ⟨rfl, hne'⟩

/-- (5.35) `A_i` meets at most two blocks of `I`. -/
theorem eg_535 {I : Finset (Finset α)} (hI : D.IsMax I) (h3 : 3 ≤ I.card) {i A : Finset α}
    (hi : i ∈ I) (hA : D.IsAi I i A) {j1 j2 j3 : Finset α} (hj1 : j1 ∈ I) (hj2 : j2 ∈ I)
    (hj3 : j3 ∈ I) (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3)
    (hm1 : (A ∩ D.P j1).Nonempty) (hm2 : (A ∩ D.P j2).Nonempty)
    (hm3 : (A ∩ D.P j3).Nonempty) : False := by
  have hIs := hI.1.1
  have b1 := hIs hj1
  have b2 := hIs hj2
  have b3 := hIs hj3
  apply hL.noQ6
  have hX : ({D.px j1, D.py j1, D.px j2, D.py j2, D.px j3, D.py j3} : Finset α) =
      D.P j1 ∪ D.P j2 ∪ D.P j3 := by
    ext x; simp [EgData.P]; tauto
  have hpair : ∀ a b : Finset α, ({D.px a, D.py a, D.px b, D.py b} : Finset α) =
      D.P a ∪ D.P b := fun a b => by ext x; simp [EgData.P]; tauto
  have hXR : D.P j1 ∪ D.P j2 ∪ D.P j3 ⊆ D.R I := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · rcases Finset.mem_union.1 h with h' | h'
      · exact eg_P_sub_R hL D hj1 h'
      · exact eg_P_sub_R hL D hj2 h'
    · exact eg_P_sub_R hL D hj3 h
  have hpar : ∀ j ∈ I, ∀ C ⊆ ({D.px j1, D.py j1, D.px j2, D.py j2, D.px j3, D.py j3} :
      Finset α), IsCycle L C → (D.px j ∈ C ↔ D.py j ∈ C) := by
    intro j hj C hC hcyc
    rw [hX] at hC
    rcases eg_inter_P_cases hL D (hIs hj) (hI.1.2 C (hC.trans hXR) hcyc j hj) with h | h
    · exact ⟨fun _ => h (eg_pyP hL D), fun _ => h (eg_pxP hL D)⟩
    · exact ⟨fun h' => absurd h' (Finset.disjoint_left.1 h (eg_pxP hL D)),
        fun h' => absurd h' (Finset.disjoint_left.1 h (eg_pyP hL D))⟩
  have n11 := eg_px_ne hL D b1
  have n22 := eg_px_ne hL D b2
  have n33 := eg_px_ne hL D b3
  have c1 := eg_P_ne hL D b1 b2 h12 (eg_pxP hL D) (eg_pxP hL D)
  have c2 := eg_P_ne hL D b1 b2 h12 (eg_pxP hL D) (eg_pyP hL D)
  have c3 := eg_P_ne hL D b1 b2 h12 (eg_pyP hL D) (eg_pxP hL D)
  have c4 := eg_P_ne hL D b1 b2 h12 (eg_pyP hL D) (eg_pyP hL D)
  have c5 := eg_P_ne hL D b1 b3 h13 (eg_pxP hL D) (eg_pxP hL D)
  have c6 := eg_P_ne hL D b1 b3 h13 (eg_pxP hL D) (eg_pyP hL D)
  have c7 := eg_P_ne hL D b1 b3 h13 (eg_pyP hL D) (eg_pxP hL D)
  have c8 := eg_P_ne hL D b1 b3 h13 (eg_pyP hL D) (eg_pyP hL D)
  have c9 := eg_P_ne hL D b2 b3 h23 (eg_pxP hL D) (eg_pxP hL D)
  have c10 := eg_P_ne hL D b2 b3 h23 (eg_pxP hL D) (eg_pyP hL D)
  have c11 := eg_P_ne hL D b2 b3 h23 (eg_pyP hL D) (eg_pxP hL D)
  have c12 := eg_P_ne hL D b2 b3 h23 (eg_pyP hL D) (eg_pyP hL D)
  refine eg_Q6 hL.clutter hL.binary (D.px j1) (D.py j1) (D.px j2) (D.py j2) (D.px j3) (D.py j3)
    ?_ ?_ ?_ ?_ (hpar j2 hj2) (hpar j3 hj3) (eg_P_not_cycle hL D b1) hA.1
    (eg_one_of_card hL D b1 hm1 (eg_534_card hL D hI h3 hi hA hj1))
    (eg_one_of_card hL D b2 hm2 (eg_534_card hL D hI h3 hi hA hj2))
    (eg_one_of_card hL D b3 hm3 (eg_534_card hL D hI h3 hi hA hj3)) ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    grind
  · rw [hX]; intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · rcases Finset.mem_union.1 h with h' | h'
      · exact eg_P_ground hL D b1 h'
      · exact eg_P_ground hL D b2 h'
    · exact eg_P_ground hL D b3 h
  · rw [hpair]; exact eg_P_cycle2 hL D b1 b2 h12
  · rw [hpair]; exact eg_P_cycle2 hL D b1 b3 h13
  · intro A' hA' hA's
    rw [hX] at hA's ⊢
    have hA'S : A' ⊆ D.R I ∪ D.V i := by
      intro x hx
      rcases Finset.mem_union.1 (hA's hx) with h | h
      · exact hA.2.1 h
      · exact Finset.mem_union_left _ (hXR h)
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hx, hxX⟩
      rcases Finset.mem_union.1 (hA's hx) with h | h
      · exact ⟨h, hxX⟩
      · exact absurd h hxX
    · rintro ⟨hx, hxX⟩
      refine ⟨?_, hxX⟩
      rcases Finset.mem_union.1 (hA.2.1 hx) with h | h
      · obtain ⟨m, hm, hxm⟩ := (eg_mem_R hL D).1 h
        have hm1' : m ≠ j1 := fun h' => hxX (by subst h'; simp [hxm])
        have hm2' : m ≠ j2 := fun h' => hxX (by subst h'; simp [hxm])
        have hm3' : m ≠ j3 := fun h' => hxX (by subst h'; simp [hxm])
        by_contra hxA'
        have hlt := eg_mu_lt hL D hm ⟨x, Finset.mem_inter.2 ⟨hx, hxm⟩⟩ (A' := A')
          fun j' hj' hne' => by
            obtain ⟨y, hy⟩ := hne'
            rw [Finset.mem_inter] at hy
            rcases Finset.mem_union.1 (hA's hy.1) with h' | h'
            · refine ⟨?_, ⟨y, Finset.mem_inter.2 ⟨h', hy.2⟩⟩⟩
              rintro rfl
              have hcard := eg_534_card hL D hI h3 hi hA hm
              have hyx : y = x := by
                by_contra hyx
                have : ({x, y} : Finset α) ⊆ A ∩ D.P j' := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact Finset.mem_inter.2 ⟨hx, hxm⟩
                  · exact Finset.mem_inter.2 ⟨h', hy.2⟩
                have := Finset.card_le_card this
                rw [Finset.card_pair (Ne.symm hyx)] at this; omega
              exact hxA' (hyx ▸ hy.1)
            · have hj'' : j' = j1 ∨ j' = j2 ∨ j' = j3 := by
                rcases Finset.mem_union.1 h' with h'' | h''
                · rcases Finset.mem_union.1 h'' with h''' | h'''
                  · exact Or.inl (eg_P_uniq hL D (hIs hj') b1 hy.2 h''')
                  · exact Or.inr (Or.inl (eg_P_uniq hL D (hIs hj') b2 hy.2 h'''))
                · exact Or.inr (Or.inr (eg_P_uniq hL D (hIs hj') b3 hy.2 h''))
              rcases hj'' with rfl | rfl | rfl
              · exact ⟨fun h => hm1' h.symm, hm1⟩
              · exact ⟨fun h => hm2' h.symm, hm2⟩
              · exact ⟨fun h => hm3' h.symm, hm3⟩
        have := hA.2.2 A' hA' hA'S
        omega
      · exact eg_V_sub hL D hA' (hIs hi) (eg_R_Z hL D hIs) hA'S h

theorem eg_PV_ne {j j' : Finset α} (hj : j ∈ Zblocks L) (hj' : j' ∈ Zblocks L) {x y : α}
    (hx : x ∈ D.P j) (hy : y ∈ D.V j') : x ≠ y := fun h =>
  eg_V_notZ hL D hj' hy (h ▸ eg_P_Z hL D hj hx)

theorem eg_VV_ne {j j' : Finset α} (hj : j ∈ Zblocks L) (hj' : j' ∈ Zblocks L) (h : j ≠ j')
    {x y : α} (hx : x ∈ D.V j) (hy : y ∈ D.V j') : x ≠ y := fun hxy =>
  Finset.disjoint_left.1 (eg_V_disj hL D hj hj' h) hx (hxy ▸ hy)


end G

end SeymourMFMC.Binary

-- ===== part H =====
namespace SeymourMFMC.Binary

variable {α : Type*} [DecidableEq α]

set_option linter.unusedSectionVars false

section H
variable {L : Finset (Finset α)} (hL : MinCE L) (D : EgData L)
include hL

theorem eg_notP_o {o j : Finset α} (ho : o ∈ Zblocks L) (hj : j ∈ Zblocks L) (hjo : j ≠ o)
    {x : α} (hx : x ∈ D.P j) : x ∉ o := fun hxo =>
  Finset.disjoint_left.1 (eg_blk_disj hL hj ho hjo) (eg_P_sub hL D hj hx) hxo

theorem eg_notV_o {o j : Finset α} (ho : o ∈ Zblocks L) (hj : j ∈ Zblocks L) {x : α}
    (hx : x ∈ D.V j) : x ∉ o := fun hxo => eg_V_notZ hL D hj hx (eg_blk_sub hL ho hxo)

theorem eg_gr_contr {o : Finset α} (ho : o ∈ Zblocks L) {x : α} (h1 : x ∈ ground L)
    (h2 : x ∉ o) : x ∈ ground (contraction L o) := by
  rw [(claim_5_18 L hL o ho).1]; exact Finset.mem_sdiff.2 ⟨h1, h2⟩

theorem eg_contr_pair {o j : Finset α} (ho : o ∈ Zblocks L) (hj : j ∈ Zblocks L) (hjo : j ≠ o)
    {a a' : α} (ha : a ∈ D.P j) (ha' : a' ∈ D.P j) :
    a = a' ∨ IsCycle (contraction L o) {a, a'} := by
  by_cases haa : a = a'
  · exact Or.inl haa
  right
  have hc := eg_P_cycle2 hL D hj ho hjo
  have he : (D.P j ∪ D.P o) \ o = D.P j := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · exact absurd (eg_P_sub hL D ho h) hx
    · intro h; exact ⟨Or.inl h, eg_notP_o hL D ho hj hjo h⟩
  have hc1 := eg_cycle_contr hc (by
    rw [he]; intro x hx
    exact eg_gr_contr hL ho (eg_P_ground hL D hj hx) (eg_notP_o hL D ho hj hjo hx))
  rw [he] at hc1
  have : ({a, a'} : Finset α) = D.P j := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [ha, ha']
    · rw [eg_P_card hL D hj, Finset.card_pair haa]
  rw [this]; exact hc1

theorem eg_537_Q {o1 o2 i : Finset α} (b1 : o1 ∈ Zblocks L) (b2 : o2 ∈ Zblocks L)
    (bi : i ∈ Zblocks L) (h12 : o1 ≠ o2) (h1i : o1 ≠ i) (h2i : o2 ≠ i) {a2 : α}
    (ha2 : a2 ∈ D.P o2) {k : α} (hk : k ∈ D.V1) :
    IsCycle (contraction L o1) {a2, D.px i, D.vv o2 k, D.vv i k} := by
  have hc3P : D.px i ∈ D.P i := eg_pxP hL D
  obtain ⟨a, ha, c, hc, hT⟩ := D.vv_cyc o2 b2 i bi h2i k hk
  have haP : a ∈ D.P o2 := by rw [eg_mem_P hL D]; exact ha
  have hcP : c ∈ D.P i := by rw [eg_mem_P hL D]; exact hc
  have hv1 : D.vv o2 k ∈ D.V o2 := eg_vv_mem_V hL D hk
  have hv2 : D.vv i k ∈ D.V i := eg_vv_mem_V hL D hk
  have hdisj : ({a, D.vv o2 k, c, D.vv i k} : Finset α) \ o1 = {a, D.vv o2 k, c, D.vv i k} := by
    rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
    intro x hx hxo
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact eg_notP_o hL D b1 b2 (Ne.symm h12) haP hxo
    · exact eg_notV_o hL D b1 b2 hv1 hxo
    · exact eg_notP_o hL D b1 bi (Ne.symm h1i) hcP hxo
    · exact eg_notV_o hL D b1 bi hv2 hxo
  have hT1 := eg_cycle_contr hT (Z := o1) (by
    rw [hdisj]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact eg_gr_contr hL b1 (eg_P_ground hL D b2 haP) (eg_notP_o hL D b1 b2 (Ne.symm h12) haP)
    · exact eg_gr_contr hL b1 (eg_V_ground hL D b2 hv1) (eg_notV_o hL D b1 b2 hv1)
    · exact eg_gr_contr hL b1 (eg_P_ground hL D bi hcP) (eg_notP_o hL D b1 bi (Ne.symm h1i) hcP)
    · exact eg_gr_contr hL b1 (eg_V_ground hL D bi hv2) (eg_notV_o hL D b1 bi hv2))
  rw [hdisj] at hT1
  have n1 := eg_PV_ne hL D b2 b2 haP hv1
  have n2 := eg_P_ne hL D b2 bi h2i haP hcP
  have n3 := eg_PV_ne hL D b2 bi haP hv2
  have n4 := eg_PV_ne hL D b2 b2 ha2 hv1
  have n5 := eg_P_ne hL D b2 bi h2i ha2 hcP
  have n6 := eg_PV_ne hL D b2 bi ha2 hv2
  have n7 := eg_PV_ne hL D bi b2 hcP hv1
  have n8 := eg_PV_ne hL D bi bi hcP hv2
  have n9 := eg_PV_ne hL D bi b2 hc3P hv1
  have n10 := eg_PV_ne hL D bi bi hc3P hv2
  have n11 := eg_P_ne hL D b2 bi h2i ha2 hc3P
  have s1 : IsCycle (contraction L o1) (insert a2 ({D.vv o2 k, c, D.vv i k} : Finset α)) := by
    refine eg_swap_cyc hT1 ?_ ?_ (eg_contr_pair hL D b1 b2 (Ne.symm h12) haP ha2)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n1, n2, n3⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n4, n5, n6⟩
  have s1' : IsCycle (contraction L o1) (insert c ({a2, D.vv o2 k, D.vv i k} : Finset α)) := by
    have := eg_perm1 a2 (D.vv o2 k) c (D.vv i k)
    rw [this] at s1; exact s1
  have s2 : IsCycle (contraction L o1)
      (insert (D.px i) ({a2, D.vv o2 k, D.vv i k} : Finset α)) := by
    refine eg_swap_cyc s1' ?_ ?_ (eg_contr_pair hL D b1 bi (Ne.symm h1i) hcP hc3P)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => n5 h.symm, n7, n8⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => n11 h.symm, n9, n10⟩
  have := eg_perm2 (D.px i) a2 (D.vv o2 k) (D.vv i k)
  rw [this] at s2; exact s2

theorem eg_537_col {o1 o2 i : Finset α} (b1 : o1 ∈ Zblocks L) (b2 : o2 ∈ Zblocks L)
    (bi : i ∈ Zblocks L) (h2i : o2 ≠ i) {a2 : α} (ha2 : a2 ∈ D.P o2) {k k' : α}
    (hk : k ∈ D.V1) (hk' : k' ∈ D.V1) (hkk : k ≠ k') (C : Finset α)
    (hC : C ⊆ ({a2, D.px i, D.vv o2 k, D.vv i k, D.vv o2 k', D.vv i k'} : Finset α))
    (hcyc : IsCycle (contraction L o1) C) : (D.vv o2 k ∈ C ↔ D.vv i k ∈ C) := by
  have hne : D.vv o2 k ≠ D.vv i k :=
    eg_VV_ne hL D b2 bi h2i (eg_vv_mem_V hL D hk) (eg_vv_mem_V hL D hk)
  apply eg_pair_even hne (B := C)
  have hB : D.Bk k ∈ blocker (contraction L o1) :=
    mem_blocker_contraction.2 ⟨D.Bk_mem k hk,
      Finset.disjoint_of_subset_right (eg_blk_sub hL b1) (D.Bk_Z k hk)⟩
  have hev := hcyc.2 (D.Bk k) hB
  have hBkZ : ∀ {j x}, j ∈ Zblocks L → x ∈ D.P j → x ∉ D.Bk k := fun hj hx h =>
    Finset.disjoint_left.1 (D.Bk_Z k hk) h (eg_P_Z hL D hj hx)
  convert hev using 2
  ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hx⟩
    · exact ⟨hx, eg_vv_Bk hL D b2 hk⟩
    · exact ⟨hx, eg_vv_Bk hL D bi hk⟩
  · rintro ⟨hx, hxB⟩
    refine ⟨?_, hx⟩
    have := hC hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hxB (hBkZ b2 ha2)
    · exact absurd hxB (hBkZ bi (eg_pxP hL D))
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd ((D.Bk_col k hk o2 b2 k' hk').1 hxB) (Ne.symm hkk)
    · exact absurd ((D.Bk_col k hk i bi k' hk').1 hxB) (Ne.symm hkk)

theorem eg_537_A1 {o1 o2 i : Finset α} (b1 : o1 ∈ Zblocks L) (b2 : o2 ∈ Zblocks L)
    (bi : i ∈ Zblocks L) (h12 : o1 ≠ o2) (h2i : o2 ≠ i) {A : Finset α}
    (hA : A ∈ L) {a1 a2 : α} (ha1 : a1 ∈ D.P o1) (ha2 : a2 ∈ D.P o2)
    (hAe : A = D.V i ∪ {a1, a2}) : D.V i ∪ {a2} ∈ contraction L o1 := by
  have ho1Z : o1 ⊆ Zset L := eg_blk_sub hL b1
  have ha1o : a1 ∈ o1 := eg_P_sub hL D b1 ha1
  have ha2o : a2 ∉ o1 := eg_notP_o hL D b1 b2 (Ne.symm h12) ha2
  have hAo : A \ o1 = D.V i ∪ {a2} := by
    rw [hAe]; ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h, hx⟩
      · exact Or.inl h
      · exact absurd (h ▸ ha1o) hx
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨Or.inl h, eg_notV_o hL D b1 bi h⟩
      · exact ⟨Or.inr (Or.inr h), h ▸ ha2o⟩
  refine mem_contraction.2 ⟨⟨A, hA, hAo.symm⟩, fun A₁ hA₁ hsub => ?_⟩
  have hA₁s : A₁ ⊆ ({a2} ∪ o1) ∪ D.V i := by
    intro x hx
    by_cases hxo : x ∈ o1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxo)
    · rcases Finset.mem_union.1 (hsub (Finset.mem_sdiff.2 ⟨hx, hxo⟩)) with h | h
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hVA₁ : D.V i ⊆ A₁ := eg_V_sub hL D hA₁ bi (by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · rw [Finset.mem_singleton.1 h]; exact eg_P_Z hL D b2 ha2
    · exact ho1Z h) hA₁s
  have ha2A₁ : a2 ∈ A₁ := by
    by_contra hn
    obtain ⟨B, hB, ha2B, ha1B⟩ := eg_sep hL b2 b1 (Ne.symm h12) (eg_P_sub hL D b2 ha2) ha1o
    have hBo : Disjoint B o1 := eg_mb_disj hL b1 hB ha1o ha1B
    have hBb := (mem_mb.1 hB).1
    have hodd := hL.binary A hA B hBb
    have hodd1 := hL.binary A₁ hA₁ B hBb
    have hAB : A ∩ B = insert a2 (D.V i ∩ B) := by
      rw [hAe]; ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h, hx⟩
        · exact Or.inr ⟨h, hx⟩
        · exact absurd (h ▸ hx) ha1B
        · exact Or.inl h
      · rintro (h | ⟨h, hx⟩)
        · exact ⟨Or.inr (Or.inr h), h ▸ ha2B⟩
        · exact ⟨Or.inl h, hx⟩
    have hA₁B : A₁ ∩ B = D.V i ∩ B := by
      ext x; simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hx, hxB⟩
        refine ⟨?_, hxB⟩
        have hxo : x ∉ o1 := fun h => Finset.disjoint_left.1 hBo hxB h
        rcases Finset.mem_union.1 (hsub (Finset.mem_sdiff.2 ⟨hx, hxo⟩)) with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.1 h ▸ hx) hn
      · rintro ⟨hx, hxB⟩; exact ⟨hVA₁ hx, hxB⟩
    have hnot : a2 ∉ D.V i ∩ B := fun h =>
      eg_V_notZ hL D bi (Finset.mem_inter.1 h).1 (eg_P_Z hL D b2 ha2)
    rw [hAB, Finset.card_insert_of_notMem hnot] at hodd
    rw [hA₁B] at hodd1
    rw [Nat.odd_iff] at hodd hodd1; omega
  apply Finset.Subset.antisymm hsub
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · exact Finset.mem_sdiff.2 ⟨hVA₁ h, eg_notV_o hL D b1 bi h⟩
  · rw [Finset.mem_singleton.1 h]; exact Finset.mem_sdiff.2 ⟨ha2A₁, ha2o⟩

theorem eg_537_n0 {I : Finset (Finset α)} (hI : D.IsMax I) {o1 o2 i : Finset α} (ho1 : o1 ∈ I)
    (ho2 : o2 ∈ I) (hi : i ∈ I) (h12 : o1 ≠ o2) (h1i : o1 ≠ i) (h2i : o2 ≠ i) {a2 : α}
    (ha2 : a2 ∈ D.P o2) : ¬ IsCycle (contraction L o1) {a2, D.px i} := by
  have hIs := hI.1.1
  have b1 := hIs ho1
  have b2 := hIs ho2
  have bi := hIs hi
  have hc3P : D.px i ∈ D.P i := eg_pxP hL D
  have d1 := eg_P_ne hL D b2 bi h2i ha2 hc3P
  have ha2o : a2 ∉ o1 := eg_notP_o hL D b1 b2 (Ne.symm h12) ha2
  intro hcyc
  have hpar : ∀ B ∈ blocker (contraction L o1), (a2 ∈ B ↔ D.px i ∈ B) :=
    fun B hB => eg_pair_cycle_mem_iff d1 hcyc hB
  obtain ⟨D0, hD0, hD0e⟩ := eg_lift hL.binary o1 d1
    (eg_gr_contr hL b1 (eg_P_ground hL D b2 ha2) ha2o) hpar
  obtain ⟨D1, hD1, hD1e, hD1o⟩ := eg_rep_reduce' hL D b1 hD0
  have hD1R : D1 ⊆ D.R I := by
    intro x hx
    by_cases hxo : x ∈ o1
    · exact eg_P_sub_R hL D ho1 (hD1o (Finset.mem_inter.2 ⟨hx, hxo⟩))
    · have : x ∈ D0 \ o1 := by rw [← hD1e]; exact Finset.mem_sdiff.2 ⟨hx, hxo⟩
      rw [hD0e] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact eg_P_sub_R hL D ho2 ha2
      · exact eg_P_sub_R hL D hi hc3P
  have hev := hI.1.2 D1 hD1R hD1 o2 ho2
  have : D1 ∩ D.P o2 = {a2} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxP⟩
      have hxo := eg_notP_o hL D b1 b2 (Ne.symm h12) hxP
      have : x ∈ D0 \ o1 := by rw [← hD1e]; exact Finset.mem_sdiff.2 ⟨hx, hxo⟩
      rw [hD0e] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · rfl
      · exact absurd (eg_P_uniq hL D bi b2 hc3P hxP) (Ne.symm h2i)
    · rintro rfl
      have : x ∈ D0 \ o1 := by rw [hD0e]; simp
      rw [← hD1e] at this
      exact ⟨(Finset.mem_sdiff.1 this).1, ha2⟩
  rw [this] at hev; simp at hev

/-- (5.37) `t = 1` (here: `t ≤ 1`). -/
theorem eg_537 {I : Finset (Finset α)} (hI : D.IsMax I) {o1 o2 i : Finset α} (ho1 : o1 ∈ I)
    (ho2 : o2 ∈ I) (hi : i ∈ I) (h12 : o1 ≠ o2) (h1i : o1 ≠ i) (h2i : o2 ≠ i) {A : Finset α}
    (hA : A ∈ L) {a1 a2 : α} (ha1 : a1 ∈ D.P o1) (ha2 : a2 ∈ D.P o2)
    (hAe : A = D.V i ∪ {a1, a2}) : D.V1.card ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.1 hc
  have hIs := hI.1.1
  have b1 := hIs ho1
  have b2 := hIs ho2
  have bi := hIs hi
  have hcl1 : IsClutter (contraction L o1) := contraction_isClutter L o1
  have hbin1 : IsBinary (contraction L o1) := contraction_isBinary hL.binary o1
  apply hL.noQ6
  apply eg_hasQ6_contr (Z := o1)
  have hc3P : D.px i ∈ D.P i := eg_pxP hL D
  have he1 : D.vv o2 k1 ∈ D.V o2 := eg_vv_mem_V hL D hk1
  have hf1 : D.vv i k1 ∈ D.V i := eg_vv_mem_V hL D hk1
  have he2 : D.vv o2 k2 ∈ D.V o2 := eg_vv_mem_V hL D hk2
  have hf2 : D.vv i k2 ∈ D.V i := eg_vv_mem_V hL D hk2
  have d1 := eg_P_ne hL D b2 bi h2i ha2 hc3P
  have d2 := eg_PV_ne hL D b2 b2 ha2 he1
  have d3 := eg_PV_ne hL D b2 bi ha2 hf1
  have d4 := eg_PV_ne hL D b2 b2 ha2 he2
  have d5 := eg_PV_ne hL D b2 bi ha2 hf2
  have d6 := eg_PV_ne hL D bi b2 hc3P he1
  have d7 := eg_PV_ne hL D bi bi hc3P hf1
  have d8 := eg_PV_ne hL D bi b2 hc3P he2
  have d9 := eg_PV_ne hL D bi bi hc3P hf2
  have d10 := eg_VV_ne hL D b2 bi h2i he1 hf1
  have d11 : D.vv o2 k1 ≠ D.vv o2 k2 := fun h => hk12 (eg_vv_inj hL D b2 hk1 hk2 h)
  have d12 := eg_VV_ne hL D b2 bi h2i he1 hf2
  have d13 := eg_VV_ne hL D bi b2 (Ne.symm h2i) hf1 he2
  have d14 : D.vv i k1 ≠ D.vv i k2 := fun h => hk12 (eg_vv_inj hL D bi hk1 hk2 h)
  have d15 := eg_VV_ne hL D b2 bi h2i he2 hf2
  have hA1 := eg_537_A1 hL D b1 b2 bi h12 h2i hA ha1 ha2 hAe
  refine eg_Q6 hcl1 hbin1 a2 (D.px i) (D.vv o2 k1) (D.vv i k1) (D.vv o2 k2) (D.vv i k2)
    ?_ ?_ (eg_537_Q hL D b1 b2 bi h12 h1i h2i ha2 hk1) (eg_537_Q hL D b1 b2 bi h12 h1i h2i ha2 hk2)
    (eg_537_col hL D b1 b2 bi h2i ha2 hk1 hk2 hk12) ?_
    (eg_537_n0 hL D hI ho1 ho2 hi h12 h1i h2i ha2) hA1 ?_ ?_ ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    grind
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact eg_gr_contr hL b1 (eg_P_ground hL D b2 ha2) (eg_notP_o hL D b1 b2 (Ne.symm h12) ha2)
    · exact eg_gr_contr hL b1 (eg_P_ground hL D bi hc3P)
        (eg_notP_o hL D b1 bi (Ne.symm h1i) hc3P)
    · exact eg_gr_contr hL b1 (eg_V_ground hL D b2 he1) (eg_notV_o hL D b1 b2 he1)
    · exact eg_gr_contr hL b1 (eg_V_ground hL D bi hf1) (eg_notV_o hL D b1 bi hf1)
    · exact eg_gr_contr hL b1 (eg_V_ground hL D b2 he2) (eg_notV_o hL D b1 b2 he2)
    · exact eg_gr_contr hL b1 (eg_V_ground hL D bi hf2) (eg_notV_o hL D b1 bi hf2)
  · intro C hC hcyc
    exact eg_537_col hL D b1 b2 bi h2i ha2 hk2 hk1 (Ne.symm hk12) C
      (hC.trans (eg_sub6 _ _ _ _ _ _)) hcyc
  · left
    refine ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨fun h => eg_V_notZ hL D bi h (eg_P_Z hL D bi hc3P), Ne.symm d1⟩
  · right
    refine ⟨Finset.mem_union_left _ hf1, ?_⟩
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨fun h => eg_VV_ne hL D b2 bi h2i he1 h rfl, Ne.symm d2⟩
  · right
    refine ⟨Finset.mem_union_left _ hf2, ?_⟩
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨fun h => eg_VV_ne hL D b2 bi h2i he2 h rfl, Ne.symm d4⟩
  · intro A' hA' hA's
    obtain ⟨⟨Ã, hÃ, hA'e⟩, _⟩ := mem_contraction.1 hA'
    have ho1Z : o1 ⊆ Zset L := eg_blk_sub hL b1
    have hBkZ : ∀ k ∈ D.V1, ∀ {j x}, j ∈ Zblocks L → x ∈ D.P j → x ∉ D.Bk k :=
      fun k hk j x hj hx h => Finset.disjoint_left.1 (D.Bk_Z k hk) h (eg_P_Z hL D hj hx)
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hx, hxX⟩
      rcases Finset.mem_union.1 (hA's hx) with h | h
      · exact ⟨h, hxX⟩
      · exact absurd h hxX
    · rintro ⟨hx, hxX⟩
      refine ⟨?_, hxX⟩
      rcases Finset.mem_union.1 hx with h | h
      · obtain ⟨k, hk, rfl⟩ := (eg_mem_V hL D).1 h
        have hkk1 : k ≠ k1 := by rintro rfl; exact hxX (by simp)
        have hkk2 : k ≠ k2 := by rintro rfl; exact hxX (by simp)
        have hmem := eg_vv_mem_of hL D hÃ bi hk (k := k) fun y hy hyB => by
          by_cases hyo : y ∈ o1
          · exact absurd (ho1Z hyo) (Finset.disjoint_left.1 (D.Bk_Z k hk) hyB)
          have hyA' : y ∈ A' := by rw [hA'e]; exact Finset.mem_sdiff.2 ⟨hy, hyo⟩
          rcases Finset.mem_union.1 (hA's hyA') with h' | h'
          · rcases Finset.mem_union.1 h' with h'' | h''
            · exact eg_V_Bk hL D bi hk h'' hyB
            · rw [Finset.mem_singleton.1 h''] at hyB; exact absurd hyB (hBkZ k hk b2 ha2)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h'
            rcases h' with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hyB (hBkZ k hk b2 ha2)
            · exact absurd hyB (hBkZ k hk bi hc3P)
            · exact absurd ((D.Bk_col k hk o2 b2 k1 hk1).1 hyB) (Ne.symm hkk1)
            · exact absurd ((D.Bk_col k hk i bi k1 hk1).1 hyB) (Ne.symm hkk1)
            · exact absurd ((D.Bk_col k hk o2 b2 k2 hk2).1 hyB) (Ne.symm hkk2)
            · exact absurd ((D.Bk_col k hk i bi k2 hk2).1 hyB) (Ne.symm hkk2)
        rw [hA'e]; exact Finset.mem_sdiff.2 ⟨hmem, eg_notV_o hL D b1 bi h⟩
      · exact absurd (by rw [Finset.mem_singleton.1 h]; simp) hxX

end H

end SeymourMFMC.Binary

-- ===== part F =====
namespace SeymourMFMC.Binary

variable {α : Type*} [DecidableEq α]

set_option linter.unusedSectionVars false

section F
variable {L : Finset (Finset α)} (hL : MinCE L) (D : EgData L)
include hL

theorem eg_card_one_of_odd {A : Finset α} {j : Finset α} (hj : j ∈ Zblocks L)
    (hodd : Odd (A ∩ D.P j).card) (hle : (A ∩ D.P j).card ≤ 1) : (A ∩ D.P j).card = 1 := by
  rcases hodd with ⟨k, hk⟩; omega

/-- The structure lemma: for every maximal valid `I`, `s = 3`, `t = 1`, and each `A_i` is
`V_i` plus one element from each other block of `I`. -/
theorem eg_SL {I : Finset (Finset α)} (hI : D.IsMax I) :
    I.card = 3 ∧ D.V1.card = 1 ∧ ∀ i ∈ I, ∃ A ∈ L, A ⊆ D.R I ∪ D.V i ∧ D.V i ⊆ A ∧
      A ∩ D.P i = ∅ ∧ ∀ j ∈ I, j ≠ i → (A ∩ D.P j).card = 1 := by
  have hIs := hI.1.1
  have h3 := eg_530 hL D hI
  have hne : I.Nonempty := by rw [← Finset.card_pos]; omega
  have hAi : ∀ i ∈ I, ∃ A, D.IsAi I i A := fun i hi => eg_exists_Ai hL D hI (hIs hi)
  -- parity is global
  have hPI : ∀ {A A'}, A ∈ L → A' ∈ L → A ⊆ D.R I ∪ D.VI I → A' ⊆ D.R I ∪ D.VI I →
      ∀ j ∈ I, (Odd (A ∩ D.Q j).card ↔ Odd (A' ∩ D.Q j).card) := by
    intro A A' hA hA' hAs hA's j hj
    have := eg_PI hL D hI.1 hne hA hA' hAs hA's hj
    rw [Nat.odd_iff, Nat.odd_iff, this]
  -- for `A_i` and `j ≠ i`: odd iff it meets `P j`, and then exactly once
  have hmeet : ∀ i ∈ I, ∀ A, D.IsAi I i A → ∀ j ∈ I, j ≠ i →
      (Odd (A ∩ D.Q j).card ↔ (A ∩ D.P j).Nonempty) := by
    intro i hi A hA j hj hji
    rw [eg_Ai_Q hL D hI hi hA hj hji]
    have hle := eg_534_card hL D hI h3 hi hA hj
    constructor
    · intro h; rw [← Finset.card_pos]; rcases h with ⟨k, hk⟩; omega
    · intro h; have := Finset.card_pos.2 h; exact ⟨0, by omega⟩
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨A0, hA0⟩ := hAi i0 hi0
  obtain ⟨j1, hj1, hj1i, hj1m⟩ := eg_536 hL D hI hi0 hA0
  obtain ⟨A1, hA1⟩ := hAi j1 hj1
  obtain ⟨j2, hj2, hj2i, hj2m⟩ := eg_536 hL D hI hj1 hA1
  have hS : ∀ i ∈ I, ∀ A, D.IsAi I i A → A ⊆ D.R I ∪ D.VI I :=
    fun i hi A hA => eg_Ai_sub_S hL D hi hA
  have hodd1 : ∀ i ∈ I, ∀ A, D.IsAi I i A → Odd (A ∩ D.Q j1).card := fun i hi A hA =>
    (hPI hA0.1 hA.1 (hS i0 hi0 A0 hA0) (hS i hi A hA) j1 hj1).1
      ((hmeet i0 hi0 A0 hA0 j1 hj1 hj1i).2 hj1m)
  have hodd2 : ∀ i ∈ I, ∀ A, D.IsAi I i A → Odd (A ∩ D.Q j2).card := fun i hi A hA =>
    (hPI hA1.1 hA.1 (hS j1 hj1 A1 hA1) (hS i hi A hA) j2 hj2).1
      ((hmeet j1 hj1 A1 hA1 j2 hj2 hj2i).2 hj2m)
  -- a third block
  obtain ⟨i, hi⟩ : ((I.erase j1).erase j2).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.pred_card_le_card_erase (s := I.erase j1) (a := j2)
    rw [Finset.card_erase_of_mem hj1] at this; omega
  have hij2 : i ≠ j2 := Finset.ne_of_mem_erase hi
  have hij1 : i ≠ j1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
  have hiI : i ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  obtain ⟨A, hA⟩ := hAi i hiI
  have hm1 := (hmeet i hiI A hA j1 hj1 (Ne.symm hij1)).1 (hodd1 i hiI A hA)
  have hm2 := (hmeet i hiI A hA j2 hj2 (Ne.symm hij2)).1 (hodd2 i hiI A hA)
  have hj12 : j1 ≠ j2 := Ne.symm hj2i
  -- `A` meets no other block
  have hnone : ∀ m ∈ I, m ≠ j1 → m ≠ j2 → A ∩ D.P m = ∅ := by
    intro m hm hm1' hm2'
    by_contra h
    rw [← ne_eq, ← Finset.nonempty_iff_ne_empty] at h
    exact eg_535 hL D hI h3 hiI hA hj1 hj2 hm hj12 (Ne.symm hm1') (Ne.symm hm2') hm1 hm2 h
  have c1 := eg_card_one_of_odd hL D (hIs hj1) (by
    rw [← eg_Ai_Q hL D hI hiI hA hj1 (Ne.symm hij1)]; exact hodd1 i hiI A hA)
    (eg_534_card hL D hI h3 hiI hA hj1)
  have c2 := eg_card_one_of_odd hL D (hIs hj2) (by
    rw [← eg_Ai_Q hL D hI hiI hA hj2 (Ne.symm hij2)]; exact hodd2 i hiI A hA)
    (eg_534_card hL D hI h3 hiI hA hj2)
  obtain ⟨a1, ha1⟩ := Finset.card_eq_one.1 c1
  obtain ⟨a2, ha2⟩ := Finset.card_eq_one.1 c2
  have ha1P : a1 ∈ D.P j1 := (Finset.mem_inter.1 (ha1 ▸ Finset.mem_singleton_self a1)).2
  have ha2P : a2 ∈ D.P j2 := (Finset.mem_inter.1 (ha2 ▸ Finset.mem_singleton_self a2)).2
  have ha1A : a1 ∈ A := (Finset.mem_inter.1 (ha1 ▸ Finset.mem_singleton_self a1)).1
  have ha2A : a2 ∈ A := (Finset.mem_inter.1 (ha2 ▸ Finset.mem_singleton_self a2)).1
  have hVA := eg_Ai_V hL D hI (hIs hiI) hA
  have hAe : A = D.V i ∪ {a1, a2} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rcases Finset.mem_union.1 (hA.2.1 hx) with h | h
      · obtain ⟨m, hm, hxm⟩ := (eg_mem_R hL D).1 h
        by_cases hmj1 : m = j1
        · subst hmj1
          have : x ∈ A ∩ D.P m := Finset.mem_inter.2 ⟨hx, hxm⟩
          rw [ha1] at this; exact Or.inr (Or.inl (Finset.mem_singleton.1 this))
        by_cases hmj2 : m = j2
        · subst hmj2
          have : x ∈ A ∩ D.P m := Finset.mem_inter.2 ⟨hx, hxm⟩
          rw [ha2] at this; exact Or.inr (Or.inr (Finset.mem_singleton.1 this))
        have := hnone m hm hmj1 hmj2
        have hx' : x ∈ A ∩ D.P m := Finset.mem_inter.2 ⟨hx, hxm⟩
        rw [this] at hx'; simp at hx'
      · exact Or.inl h
    · rintro (h | rfl | rfl)
      exacts [hVA h, ha1A, ha2A]
  -- (5.37) and (5.16): `t = 1`
  have ht1 : D.V1.card ≤ 1 := eg_537 hL D hI hj1 hj2 hiI hj12 (Ne.symm hij1) (Ne.symm hij2)
    hA.1 ha1P ha2P hAe
  have hA3 := claim_5_16 L hL A hA.1
  have hAc : A.card ≤ D.V1.card + 2 := by
    rw [hAe]
    calc (D.V i ∪ {a1, a2}).card ≤ (D.V i).card + ({a1, a2} : Finset α).card :=
          Finset.card_union_le _ _
      _ ≤ D.V1.card + 2 := by
          rw [eg_V_card hL D (hIs hiI)]; have := Finset.card_le_two (a := a1) (b := a2); omega
  have ht : D.V1.card = 1 := by omega
  -- `i` is odd as well
  have hAPi : A ∩ D.P i = ∅ := hnone i hiI hij1 hij2
  have hoddi : ∀ i' ∈ I, ∀ A', D.IsAi I i' A' → Odd (A' ∩ D.Q i).card := by
    intro i' hi' A' hA'
    refine (hPI hA.1 hA'.1 (hS i hiI A hA) (hS i' hi' A' hA') i hiI).1 ?_
    have : A ∩ D.Q i = D.V i := by
      unfold EgData.Q
      rw [Finset.inter_union_distrib_left, hAPi, Finset.empty_union, Finset.inter_eq_right.2 hVA]
    rw [this, eg_V_card hL D (hIs hiI), ht]; exact odd_one
  -- `s = 3`
  have hIeq : I = {j1, j2, i} := by
    apply Finset.Subset.antisymm _ (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hj1, hj2, hiI])
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hcon
    push Not at hcon
    obtain ⟨Am, hAm⟩ := hAi m hm
    exact eg_535 hL D hI h3 hm hAm hj1 hj2 hiI hj12 (Ne.symm hij1) (Ne.symm hij2)
      ((hmeet m hm Am hAm j1 hj1 (Ne.symm hcon.1)).1 (hodd1 m hm Am hAm))
      ((hmeet m hm Am hAm j2 hj2 (Ne.symm hcon.2.1)).1 (hodd2 m hm Am hAm))
      ((hmeet m hm Am hAm i hiI (Ne.symm hcon.2.2)).1 (hoddi m hm Am hAm))
  have hall : ∀ j ∈ I, ∀ i' ∈ I, ∀ A', D.IsAi I i' A' → Odd (A' ∩ D.Q j).card := by
    intro j hj i' hi' A' hA'
    rw [hIeq] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact hodd1 i' hi' A' hA'
    · exact hodd2 i' hi' A' hA'
    · exact hoddi i' hi' A' hA'
  refine ⟨by rw [hIeq, Finset.card_insert_of_notMem (by simp [hj12, Ne.symm hij1]),
      Finset.card_pair (Ne.symm hij2)], ht, fun i' hi' => ?_⟩
  obtain ⟨A', hA'⟩ := hAi i' hi'
  refine ⟨A', hA'.1, hA'.2.1, eg_Ai_V hL D hI (hIs hi') hA', ?_, fun j hj hji => ?_⟩
  · have hodd := hall i' hi' i' hi' A' hA'
    have hQ : A' ∩ D.Q i' = (A' ∩ D.P i') ∪ D.V i' := by
      unfold EgData.Q
      rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.2 (eg_Ai_V hL D hI (hIs hi') hA')]
    have hdisj : Disjoint (A' ∩ D.P i') (D.V i') :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_left.2 fun x hx hxV =>
          eg_V_notZ hL D (hIs hi') hxV (eg_P_Z hL D (hIs hi') hx))
    rw [hQ, Finset.card_union_of_disjoint hdisj, eg_V_card hL D (hIs hi'), ht] at hodd
    have hle := eg_534_card hL D hI h3 hi' hA' hi'
    rw [← Finset.card_eq_zero]
    rcases hodd with ⟨k, hk⟩; omega
  · have := hall j hj i' hi' A' hA'
    rw [eg_Ai_Q hL D hI hi' hA' hj hji] at this
    exact eg_card_one_of_odd hL D (hIs hj) this (eg_534_card hL D hI h3 hi' hA' hj)

include D in
/-- The finale (5.39). -/
theorem eg_final : False := by
  have h4 := claim_5_17 L hL
  -- two blocks and a maximal valid `I` through them
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := Zblocks L) (n := 2) (by omega)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hTc
  have ha : a ∈ Zblocks L := hT (by simp)
  have hb : b ∈ Zblocks L := hT (by simp)
  obtain ⟨I, hI, -⟩ := eg_exists_max hL D (eg_valid_pair hL D ha hb hab)
    (by rw [Finset.card_pair hab])
  have hIs := hI.1.1
  obtain ⟨hI3, -, hSLI⟩ := eg_SL hL D hI
  -- a block `d ∉ I`
  obtain ⟨d, hd⟩ : (Zblocks L \ I).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.le_card_sdiff I (Zblocks L); omega
  rw [Finset.mem_sdiff] at hd
  obtain ⟨hdb, hdI⟩ := hd
  have hed : D.px d ∈ D.P d := eg_pxP hL D
  obtain ⟨C, hC, hCs, heC⟩ := eg_badcyc hL D hI hdb hdI hed
  -- an odd block `j` of `C`
  obtain ⟨j, hj, hjodd⟩ : ∃ j ∈ I, Odd (C ∩ D.P j).card := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j0, hj0⟩ : I.Nonempty := by rw [← Finset.card_pos]; omega
    exact eg_weight hL D hIs hdb hdI hed hC hCs heC hj0 fun j hj _ =>
      Nat.not_odd_iff_even.1 (hcon j hj)
  have hjd : j ≠ d := fun h => hdI (h ▸ hj)
  -- cycles through each element of `{x_d, y_d}` with odd `j`-part
  have hkey : ∀ f ∈ D.P d, ∃ C2, IsCycle L C2 ∧ C2 ⊆ D.R I ∪ {f} ∧ f ∈ C2 ∧
      Odd (C2 ∩ D.P j).card := by
    intro f hf
    by_cases hfe : f = D.px d
    · subst hfe; exact ⟨C, hC, hCs, heC, hjodd⟩
    have hdj : d ≠ j := Ne.symm hjd
    refine ⟨symmDiff C (D.P d ∪ D.P j), isCycle_symmDiff hC (eg_P_cycle2 hL D hdb (hIs hj) hdj),
      ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases Finset.mem_union.1 (hCs h1) with h | h
        · exact Finset.mem_union_left _ h
        · rw [Finset.mem_singleton.1 h] at h2
          exact absurd (Finset.mem_union_left _ hed) h2
      · rcases Finset.mem_union.1 h1 with h | h
        · have hxe : x ≠ D.px d := fun h' => h2 (h' ▸ heC)
          rw [eg_P_third hL D hdb h hf hed hfe hxe]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact Finset.mem_union_left _ (eg_P_sub_R hL D hj h)
    · rw [Finset.mem_symmDiff]
      right
      refine ⟨Finset.mem_union_left _ hf, fun hfC => ?_⟩
      rcases Finset.mem_union.1 (hCs hfC) with h | h
      · exact Finset.disjoint_left.1 (eg_R_disj_P hL D hIs hdb hdI) h hf
      · exact hfe (Finset.mem_singleton.1 h)
    · have := eg_full_parity hL D hdb (hIs hj) hdj (hIs hj) C
      rw [Nat.odd_iff] at hjodd ⊢; omega
  -- `I' = (I - j) + d` is valid
  set I' := insert d (I.erase j) with hI'def
  have hI's : I' ⊆ Zblocks L :=
    Finset.insert_subset hdb ((Finset.erase_subset _ _).trans hIs)
  have hRI' : ∀ x, x ∈ D.R I' → x ∈ D.P d ∨ x ∈ D.R I := by
    intro x hx
    rcases (eg_R_insert hL D).1 hx with h | h
    · exact Or.inl h
    · exact Or.inr (eg_R_mono hL D (Finset.erase_subset _ _) h)
  have hRI'j : ∀ x, x ∈ D.R I' → x ∉ D.P j := by
    intro x hx hxj
    rcases (eg_R_insert hL D).1 hx with h | h
    · exact eg_P_ne hL D hdb (hIs hj) (Ne.symm hjd) h hxj rfl
    · obtain ⟨m, hm, hxm⟩ := (eg_mem_R hL D).1 h
      have := eg_P_uniq hL D (hIs (Finset.mem_of_mem_erase hm)) (hIs hj) hxm hxj
      exact Finset.ne_of_mem_erase hm this
  have hvalid : D.Valid I' := by
    refine ⟨hI's, fun C' hC's hC' m hm => ?_⟩
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hle : (C' ∩ D.P d).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (eg_P_card hL D hdb).le
    have hmI : m ≠ d → m ∈ I := fun h =>
      Finset.mem_of_mem_erase ((Finset.mem_insert.1 hm).resolve_left h)
    have hcases : (C' ∩ D.P d).card = 0 ∨ (C' ∩ D.P d).card = 1 ∨ (C' ∩ D.P d).card = 2 := by
      omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero] at h0
      have hmd : m ≠ d := by rintro rfl; rw [h0] at hodd; simp at hodd
      have hC'I : C' ⊆ D.R I := by
        intro x hx
        rcases hRI' x (hC's hx) with h | h
        · have : x ∈ C' ∩ D.P d := Finset.mem_inter.2 ⟨hx, h⟩
          rw [h0] at this; simp at this
        · exact h
      exact (Nat.not_even_iff_odd.2 hodd) (hI.1.2 C' hC'I hC' m (hmI hmd))
    · obtain ⟨f, hf⟩ := Finset.card_eq_one.1 h1
      have hfC : f ∈ C' := (Finset.mem_inter.1 (hf ▸ Finset.mem_singleton_self f)).1
      have hfd : f ∈ D.P d := (Finset.mem_inter.1 (hf ▸ Finset.mem_singleton_self f)).2
      obtain ⟨C2, hC2, hC2s, hfC2, hC2odd⟩ := hkey f hfd
      have hE : symmDiff C' C2 ⊆ D.R I := by
        intro x hx
        rw [Finset.mem_symmDiff] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hRI' x (hC's h1) with h | h
          · have : x ∈ C' ∩ D.P d := Finset.mem_inter.2 ⟨h1, h⟩
            rw [hf, Finset.mem_singleton] at this
            exact absurd (this ▸ hfC2) h2
          · exact h
        · rcases Finset.mem_union.1 (hC2s h1) with h | h
          · exact h
          · rw [Finset.mem_singleton.1 h] at h2; exact absurd hfC h2
      have hev := hI.1.2 _ hE (isCycle_symmDiff hC' hC2) j hj
      have hC'j : C' ∩ D.P j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        exact hRI'j x (hC's (Finset.mem_inter.1 hx).1) (Finset.mem_inter.1 hx).2
      have := eg_card_symmDiff_inter_mod C' C2 (D.P j)
      rw [hC'j] at this
      rw [Nat.even_iff] at hev; rw [Nat.odd_iff] at hC2odd; simp at this; omega
    · have hPd : D.P d ⊆ C' := by
        have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : C' ∩ D.P d ⊆ D.P d)
          (by rw [h2, eg_P_card hL D hdb])
        rw [← this]; exact Finset.inter_subset_left
      have hmd : m ≠ d := by rintro rfl; rw [h2] at hodd; exact absurd hodd (by decide)
      have hE : symmDiff C' (D.P d ∪ D.P j) ⊆ D.R I := by
        intro x hx
        rw [Finset.mem_symmDiff] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hRI' x (hC's h1) with h | h
          · exact absurd (Finset.mem_union_left _ h) h2
          · exact h
        · rcases Finset.mem_union.1 h1 with h | h
          · exact absurd (hPd h) h2
          · exact eg_P_sub_R hL D hj h
      have hev := hI.1.2 _ hE (isCycle_symmDiff hC' (eg_P_cycle2 hL D hdb (hIs hj)
        (Ne.symm hjd))) m (hmI hmd)
      have := eg_full_parity hL D hdb (hIs hj) (Ne.symm hjd) (hIs (hmI hmd)) C'
      rw [Nat.even_iff] at hev; rw [Nat.odd_iff] at hodd; omega
  have hI'c : I'.card = 3 := by
    rw [hI'def, Finset.card_insert_of_notMem (fun h => hdI (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hj, hI3]
  obtain ⟨I'', hI'', hsub⟩ := eg_exists_max hL D hvalid (by omega)
  obtain ⟨hI''3, -, hSLI''⟩ := eg_SL hL D hI''
  have hI''eq : I'' = I' := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rw [hI''eq] at hSLI''
  -- a common block `i`
  obtain ⟨i, hi⟩ : (I.erase j).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hj]; omega
  have hiI : i ∈ I := Finset.mem_of_mem_erase hi
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  have hiI' : i ∈ I' := Finset.mem_insert_of_mem hi
  have hid : i ≠ d := fun h => hdI (h ▸ hiI)
  obtain ⟨A, hA, hAs, hVA, hAi, hAj⟩ := hSLI i hiI
  obtain ⟨A', hA', hA's, hVA', hA'i, hA'j⟩ := hSLI'' i hiI'
  set J := insert d I with hJdef
  have hJ : J ⊆ Zblocks L := Finset.insert_subset hdb hIs
  have hS := eg_symmDiff_mem_isCycle hL.binary hA hA'
  have hSJ : symmDiff A A' ⊆ D.R J := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases Finset.mem_union.1 (hAs h1) with h | h
      · exact (eg_R_insert hL D).2 (Or.inr h)
      · exact absurd (hVA' h) h2
    · rcases Finset.mem_union.1 (hA's h1) with h | h
      · rcases hRI' x h with h' | h'
        · exact (eg_R_insert hL D).2 (Or.inl h')
        · exact (eg_R_insert hL D).2 (Or.inr h')
      · exact absurd (hVA h) h2
  have hAd : A ∩ D.P d = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter] at hx
    rcases Finset.mem_union.1 (hAs hx.1) with h | h
    · exact Finset.disjoint_left.1 (eg_R_disj_P hL D hIs hdb hdI) h hx.2
    · exact eg_V_notZ hL D (hIs hiI) h (eg_P_Z hL D hdb hx.2)
  have hA'j0 : A' ∩ D.P j = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter] at hx
    rcases Finset.mem_union.1 (hA's hx.1) with h | h
    · exact hRI'j x h hx.2
    · exact eg_V_notZ hL D (hIs hiI) h (eg_P_Z hL D (hIs hj) hx.2)
  refine eg_odd_two hL D hJ hS hSJ (o1 := j) (o2 := d) (Finset.mem_insert_of_mem hj)
    (Finset.mem_insert_self _ _) hjd ?_ ?_ ?_
  · rw [Nat.odd_iff, eg_card_symmDiff_inter_mod, hAj j hj (Ne.symm hij), hA'j0]; simp
  · rw [Nat.odd_iff, eg_card_symmDiff_inter_mod, hAd,
      hA'j d (Finset.mem_insert_self _ _) (Ne.symm hid)]; simp
  · intro m hm hmj hmd
    have hmI : m ∈ I := (Finset.mem_insert.1 hm).resolve_left hmd
    rw [Nat.even_iff, eg_card_symmDiff_inter_mod]
    by_cases hmi : m = i
    · subst hmi; rw [hAi, hA'i]; simp
    · have hmI' : m ∈ I' := Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hmj, hmI⟩)
      rw [hAj m hmI hmi, hA'j m hmI' hmi]

end F

/-- `minCE_false`, the end of Seymour's proof. -/
theorem eg_minCE_false {L : Finset (Finset α)} (hL : MinCE L) : False := by
  obtain ⟨D⟩ := eg_exists_data hL
  exact eg_final hL D

end SeymourMFMC.Binary

namespace SeymourMFMC.Binary

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L) :
    False :=
  eg_minCE_false hL

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L) :
    False := by
  exact SeymourMFMC.Binary.solution_inner L hL
