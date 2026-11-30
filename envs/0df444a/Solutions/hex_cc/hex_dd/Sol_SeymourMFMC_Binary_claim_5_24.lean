-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:32:20.059196+00:00
-- url     : https://prove2.me/submissions/d324f69f-21f3-4eb8-b470-f1713521ee08

import Mathlib
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Theorems.hex_f8.hex_94.Thm_SeymourMFMC_Binary_zblock_spec
import Theorems.hex_d5.hex_b5.Thm_SeymourMFMC_Binary_claim_5_11
import Theorems.hex_88.hex_76.Thm_SeymourMFMC_Binary_claim_5_12
import Theorems.hex_b3.hex_d4.Thm_SeymourMFMC_Binary_claim_5_13
import Theorems.hex_3d.hex_c3.Thm_SeymourMFMC_Binary_claim_5_18
import Theorems.hex_7c.hex_dc.Thm_SeymourMFMC_Binary_claim_5_22

namespace SeymourMFMC.Binary

variable {α : Type*} [DecidableEq α]

private lemma sE_zset_ground {L : Finset (Finset α)} {z : α} (hz : z ∈ Zset L) :
    z ∈ ground L := (Finset.mem_filter.mp hz).1

private lemma sE_blk_of_mem {L : Finset (Finset α)} {Zi : Finset α} (hZi : Zi ∈ Zblocks L) :
    ∃ z ∈ Zset L, Zblock L z = Zi := by
  unfold Zblocks at hZi
  exact Finset.mem_image.mp hZi

private lemma sE_blk_sub {L : Finset (Finset α)} (hL : MinCE L) {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) : Zi ⊆ Zset L := by
  obtain ⟨z, hz, rfl⟩ := sE_blk_of_mem hZi
  exact (zblock_spec L hL z hz).2.1

private lemma sE_blk_eq {L : Finset (Finset α)} (hL : MinCE L) {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) {x : α} (hx : x ∈ Zi) : Zblock L x = Zi := by
  obtain ⟨z, hz, rfl⟩ := sE_blk_of_mem hZi
  exact (zblock_spec L hL z hz).2.2.1 x hx

private lemma sE_blk_disj {L : Finset (Finset α)} (hL : MinCE L) {Zi Zj : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj) : Disjoint Zi Zj := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  exact hij ((sE_blk_eq hL hZi hxi).symm.trans (sE_blk_eq hL hZj hxj))

private lemma sE_blk_mb {L : Finset (Finset α)} (hL : MinCE L) {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) {B : Finset α} (hB : B ∈ mb L) {x : α} (hx : x ∈ Zi)
    (hxB : x ∈ B) : Zi ⊆ B := by
  obtain ⟨z, hz, rfl⟩ := sE_blk_of_mem hZi
  exact (zblock_spec L hL z hz).2.2.2.2 B hB ⟨x, Finset.mem_inter.mpr ⟨hxB, hx⟩⟩

private lemma sE_blk_nonempty {L : Finset (Finset α)} {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) : Zi.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := sE_blk_of_mem hZi
  exact ⟨z, Finset.mem_union_left _ (mem_point_self L z)⟩

private lemma sE_partner {L : Finset (Finset α)} (hL : MinCE L) {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) {x : α} (hx : x ∈ Zi) :
    ∃ y ∈ Zi, y ∈ Zset L ∧ Arrow L y x ∧ Arrow L x y := by
  have hxZ := sE_blk_sub hL hZi hx
  obtain ⟨⟨y, hyZ, hyx, hxy, hblk, -, -⟩, -⟩ := zblock_spec L hL x hxZ
  refine ⟨y, ?_, hyZ, hyx, hxy⟩
  rw [← sE_blk_eq hL hZi hx, hblk]
  exact Finset.mem_union_right _ (mem_point_self L y)

private lemma sE_point_sub_zset {L : Finset (Finset α)} (hL : MinCE L) {a : α}
    (ha : a ∈ Zset L) : point L a ⊆ Zset L := by
  intro b hb
  exact (zblock_spec L hL a ha).2.1 (Finset.mem_union_left _ hb)

private lemma sE_notpt {L : Finset (Finset α)} (hL : MinCE L) {a b : α}
    (ha : a ∈ Zset L) (hb : b ∉ Zset L) : b ∉ point L a :=
  fun h => hb (sE_point_sub_zset hL ha h)

private lemma sE_U {L : Finset (Finset α)} {Zi : Finset α} {u : α} (hu : u ∈ Ustar L Zi) :
    u ∈ ground L ∧ u ∉ Zset L ∧ (Zset L).filter (fun z => Arrow L z u) = Zi ∧
      IsInitial (contraction L Zi) u := by
  unfold Ustar Ublock at hu
  simp only [Finset.mem_filter, Finset.mem_sdiff] at hu
  exact ⟨hu.1.1.1, hu.1.1.2, hu.1.2, hu.2⟩

private lemma sE_arrow_U {L : Finset (Finset α)} {Zi : Finset α} {u : α}
    (hu : u ∈ Ustar L Zi) {z : α} (hz : z ∈ Zset L) : Arrow L z u ↔ z ∈ Zi := by
  rw [← (sE_U hu).2.2.1, Finset.mem_filter]
  exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩

/-- From `¬ Arrow a b` with `b ∉ ⟨a⟩` obtain a separating member of `mb(L)`. -/
private lemma sE_sep {L : Finset (Finset α)} {a b : α} (ha : a ∈ ground L) (hb : b ∈ ground L)
    (hnb : b ∉ point L a) (hn : ¬ Arrow L a b) : ∃ B ∈ mb L, a ∈ B ∧ b ∉ B := by
  by_contra hcon
  push Not at hcon
  exact hn ⟨ha, hb, hcon, hnb⟩

private lemma sE_U_ne {L : Finset (Finset α)} (hL : MinCE L) {Zi Zj : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj) {u v : α}
    (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) : v ∉ point L u := by
  intro hvu
  have hug := (sE_U hu).1
  have hpar := (mem_point_iff hL.clutter hL.binary hug).mp hvu
  apply hij
  ext z
  constructor
  · intro hz
    have hzZ := sE_blk_sub hL hZi hz
    rw [← sE_arrow_U hv hzZ]
    obtain ⟨hzg, -, hmb, -⟩ := (sE_arrow_U hu hzZ).mpr hz
    refine ⟨hzg, hpar.1, fun B hB hzB => ?_, sE_notpt hL hzZ (sE_U hv).2.1⟩
    exact (hpar.2 B (mem_mb.mp hB).1).mp (hmb B hB hzB)
  · intro hz
    have hzZ := sE_blk_sub hL hZj hz
    rw [← sE_arrow_U hu hzZ]
    obtain ⟨hzg, -, hmb, -⟩ := (sE_arrow_U hv hzZ).mpr hz
    refine ⟨hzg, hug, fun B hB hzB => ?_, sE_notpt hL hzZ (sE_U hu).2.1⟩
    exact (hpar.2 B (mem_mb.mp hB).1).mpr (hmb B hB hzB)

omit [DecidableEq α] in
private lemma sE_sum_aux (B : Finset α) (w f g : α → ℕ) (h : ∀ a ∈ B, w a + f a = 1 + g a) :
    ∑ a ∈ B, w a + ∑ a ∈ B, f a = B.card + ∑ a ∈ B, g a := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h, Finset.sum_add_distrib]
  simp

private lemma sE_ind (B : Finset α) (c : α) :
    ∑ a ∈ B, (if a = c then 1 else 0) = if c ∈ B then 1 else 0 :=
  Finset.sum_ite_eq' B c (fun _ => 1)

/-- The weight of (5.20): delete `u`, replicate `xi` and `v`. -/
private def sE_w (u xi v : α) : α → ℕ := fun a => if a = u then 0 else if a = xi ∨ a = v then 2 else 1

private lemma sE_w_sum (B : Finset α) {u xi v : α} (h1 : u ≠ xi) (h2 : u ≠ v) (h3 : xi ≠ v) :
    ∑ a ∈ B, sE_w u xi v a + (if u ∈ B then 1 else 0) =
      B.card + ((if xi ∈ B then 1 else 0) + (if v ∈ B then 1 else 0)) := by
  have h := sE_sum_aux B (sE_w u xi v) (fun a => if a = u then 1 else 0)
    (fun a => (if a = xi then 1 else 0) + (if a = v then 1 else 0)) (by
      intro a _
      unfold sE_w
      by_cases ha : a = u
      · simp [ha, h1, h2]
      · by_cases hb : a = xi
        · simp [hb, h3, h1.symm]
        · by_cases hc : a = v
          · simp [hc, h2.symm, h3.symm]
          · simp [ha, hb, hc])
  rw [Finset.sum_add_distrib, sE_ind, sE_ind, sE_ind] at h
  exact h

/-- (5.20), lower bound: every member of `b(L)` has `w`-weight at least `τ`. -/
private lemma sE_w_ge {L : Finset (Finset α)} (hL : MinCE L) {Zi Zj : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj) {u v xi : α}
    (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v) (hxi : xi ∈ Zi) :
    ∀ B ∈ blocker L, tau L ≤ ∑ a ∈ B, sE_w u xi v a := by
  have hxiZ := sE_blk_sub hL hZi hxi
  have h1 : u ≠ xi := fun h => (sE_U hu).2.1 (h ▸ hxiZ)
  have h2 : u ≠ v := fun h => sE_U_ne hL hZi hZj hij hu hv (h ▸ mem_point_self L u)
  have h3 : xi ≠ v := fun h => (sE_U hv).2.1 (h ▸ hxiZ)
  intro B hB
  have hs := sE_w_sum B h1 h2 h3
  have ht := tau_le_card hB
  by_cases huB : u ∈ B
  · rw [if_pos huB] at hs
    by_cases hcard : B.card = tau L
    · have hBmb : B ∈ mb L := mem_mb.mpr ⟨hB, hcard⟩
      by_cases hd : Disjoint B Zi
      · have hvB : v ∈ B := by
          by_contra hvB
          exact huv ⟨B, hBmb, huB, hvB, hd⟩
        rw [if_pos hvB] at hs
        split_ifs at hs <;> omega
      · obtain ⟨z, hzB, hzi⟩ := Finset.not_disjoint_iff.mp hd
        have hxiB : xi ∈ B := sE_blk_mb hL hZi hBmb hzi hzB hxi
        rw [if_pos hxiB] at hs
        split_ifs at hs <;> omega
    · split_ifs at hs <;> omega
  · rw [if_neg huB] at hs
    split_ifs at hs <;> omega

/-- (5.20): the member `B₀`. -/
private lemma sE_B0 {L : Finset (Finset α)} (hL : MinCE L) {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) {u v xi : α}
    (hu : u ∈ Ustar L Zi) (huv : Imp L Zi u v) (hxi : xi ∈ Zi) :
    ∃ B₀ ∈ mb L, u ∈ B₀ ∧ xi ∉ B₀ ∧ v ∈ B₀ ∧ Disjoint B₀ Zi := by
  have hxiZ := sE_blk_sub hL hZi hxi
  have hug := (sE_U hu).1
  have hnarr : ¬ Arrow L u xi := fun h => (sE_U hu).2.1 (claim_5_12 L hL xi u hxiZ h)
  have hnpt : xi ∉ point L u := by
    intro h
    exact (sE_U hu).2.1 (sE_point_sub_zset hL hxiZ
      (mem_point_comm hL.clutter hL.binary hug h))
  obtain ⟨B₀, hB₀, huB, hxiB⟩ := sE_sep hug (sE_zset_ground hxiZ) hnpt hnarr
  have hd : Disjoint B₀ Zi := by
    rw [Finset.disjoint_left]
    intro z hzB hzi
    exact hxiB (sE_blk_mb hL hZi hB₀ hzi hzB hxi)
  have hvB : v ∈ B₀ := by
    by_contra hvB
    exact huv ⟨B₀, hB₀, huB, hvB, hd⟩
  exact ⟨B₀, hB₀, huB, hxiB, hvB, hd⟩

private lemma sE_tauW {L : Finset (Finset α)} (hL : MinCE L) {Zi Zj : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj) {u v xi : α}
    (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v) (hxi : xi ∈ Zi) :
    tauW L (sE_w u xi v) = tau L := by
  have hxiZ := sE_blk_sub hL hZi hxi
  have h1 : u ≠ xi := fun h => (sE_U hu).2.1 (h ▸ hxiZ)
  have h2 : u ≠ v := fun h => sE_U_ne hL hZi hZj hij hu hv (h ▸ mem_point_self L u)
  have h3 : xi ≠ v := fun h => (sE_U hv).2.1 (h ▸ hxiZ)
  obtain ⟨B₀, hB₀, huB, hxiB, hvB, -⟩ := sE_B0 hL hZi hu huv hxi
  obtain ⟨hB₀b, hB₀c⟩ := mem_mb.mp hB₀
  have hs := sE_w_sum B₀ h1 h2 h3
  rw [if_pos huB, if_neg hxiB, if_pos hvB] at hs
  apply le_antisymm
  · have := tauW_le (sE_w u xi v) hB₀b
    omega
  · obtain ⟨B, hB, hBeq⟩ := exists_tauW (sE_w u xi v) ⟨B₀, hB₀b⟩
    rw [← hBeq]
    exact sE_w_ge hL hZi hZj hij hu hv huv hxi B hB

/-- (5.20): every element outside `Zⱼ ∪ {u}` lies in a member of `b(L)` of weight `τ`. -/
private lemma sE_cover {L : Finset (Finset α)} (hL : MinCE L) {Zi Zj : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj) {u v xi : α}
    (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v) (hxi : xi ∈ Zi)
    (a : α) (ha : a ∈ ground L) (haj : a ∉ Zj) :
    ∃ B ∈ blocker L, a ∈ B ∧ ∑ x ∈ B, sE_w u xi v x = tau L := by
  have hxiZ := sE_blk_sub hL hZi hxi
  have h1 : u ≠ xi := fun h => (sE_U hu).2.1 (h ▸ hxiZ)
  have h2 : u ≠ v := fun h => sE_U_ne hL hZi hZj hij hu hv (h ▸ mem_point_self L u)
  have h3 : xi ≠ v := fun h => (sE_U hv).2.1 (h ▸ hxiZ)
  have hvg := (sE_U hv).1
  obtain ⟨B₀, hB₀, huB, hxiB, hvB, hd0⟩ := sE_B0 hL hZi hu huv hxi
  obtain ⟨hB₀b, hB₀c⟩ := mem_mb.mp hB₀
  by_cases haB : a ∈ B₀
  · refine ⟨B₀, hB₀b, haB, ?_⟩
    have hs := sE_w_sum B₀ h1 h2 h3
    rw [if_pos huB, if_neg hxiB, if_pos hvB] at hs
    omega
  -- a ∉ B₀ : show ¬ Arrow a v
  have hnpt : v ∉ point L a := by
    intro h
    exact haB (point_subset_of_mem_blocker hL.clutter hL.binary hB₀b hvB
      (mem_point_comm hL.clutter hL.binary ha h))
  have hnarr : ¬ Arrow L a v := by
    intro hav
    by_cases hj : (B₀ ∩ Zj).Nonempty
    · obtain ⟨z0, hz0⟩ := hj
      rw [Finset.mem_inter] at hz0
      have hZjB : Zj ⊆ B₀ := sE_blk_mb hL hZj hB₀ hz0.2 hz0.1
      -- find z ∈ Z \ Zj with z = a or z → a
      have hex : ∃ z ∈ Zset L, z ∉ Zj ∧ (∀ B ∈ mb L, z ∈ B → a ∈ B) := by
        by_cases haZ : a ∈ Zset L
        · exact ⟨a, haZ, haj, fun _ _ h => h⟩
        · obtain ⟨z, hzZ, hza⟩ := claim_5_11 L hL a ha haZ
          refine ⟨z, hzZ, fun hzj => haB (hza.2.2.1 B₀ hB₀ (hZjB hzj)), hza.2.2.1⟩
      obtain ⟨z, hzZ, hzj, hza⟩ := hex
      have hzv : Arrow L z v :=
        ⟨sE_zset_ground hzZ, hvg, fun B hB hzB => hav.2.2.1 B hB (hza B hB hzB),
          sE_notpt hL hzZ (sE_U hv).2.1⟩
      exact hzj ((sE_arrow_U hv hzZ).mp hzv)
    · have hd : Disjoint B₀ Zj := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp hj
      obtain ⟨hgr, htau, hcl, hbin, -, -, -⟩ := claim_5_18 L hL Zj hZj
      have hB₀j : B₀ ∈ blocker (contraction L Zj) := mem_blocker_contraction.mpr ⟨hB₀b, hd⟩
      have hvZj : v ∉ Zj := fun h => (sE_U hv).2.1 (sE_blk_sub hL hZj h)
      have hagj : a ∈ ground (contraction L Zj) := by
        rw [hgr]; exact Finset.mem_sdiff.mpr ⟨ha, haj⟩
      have hvgj : v ∈ ground (contraction L Zj) := by
        rw [hgr]; exact Finset.mem_sdiff.mpr ⟨hvg, hvZj⟩
      have hinit := (sE_U hv).2.2.2
      apply hinit.2 a hagj
      refine ⟨hagj, hvgj, fun B hB haB' => ?_, ?_⟩
      · obtain ⟨hBb, hBc⟩ := mem_mb.mp hB
        obtain ⟨hBL, -⟩ := mem_blocker_contraction.mp hBb
        exact hav.2.2.1 B (mem_mb.mpr ⟨hBL, hBc.trans htau⟩) haB'
      · intro hpt
        have := ((mem_point_iff hcl hbin hagj).mp hpt).2 B₀ hB₀j
        exact haB (this.mpr hvB)
  obtain ⟨B₁, hB₁, haB₁, hvB₁⟩ := sE_sep ha hvg hnpt hnarr
  obtain ⟨hB₁b, hB₁c⟩ := mem_mb.mp hB₁
  refine ⟨B₁, hB₁b, haB₁, ?_⟩
  have hs := sE_w_sum B₁ h1 h2 h3
  rw [if_neg hvB₁] at hs
  -- xi ∈ B₁ ↔ u ∈ B₁
  have hiff : xi ∈ B₁ ↔ u ∈ B₁ := by
    constructor
    · intro hx
      exact ((sE_arrow_U hu hxiZ).mpr hxi).2.2.1 B₁ hB₁ hx
    · intro huB₁
      by_contra hx
      have hd : Disjoint B₁ Zi := by
        rw [Finset.disjoint_left]
        intro z hzB hzi
        exact hx (sE_blk_mb hL hZi hB₁ hzi hzB hxi)
      exact huv ⟨B₁, hB₁, huB₁, hvB₁, hd⟩
  by_cases hx : xi ∈ B₁
  · rw [if_pos (hiff.mp hx), if_pos hx] at hs; omega
  · rw [if_neg (fun h => hx (hiff.mpr h)), if_neg hx] at hs; omega

/-- (Basic count) `|T ∩ B| = ∑_{t ∈ T} [t ∈ B]`. -/
private lemma sE_card_inter (T B : Finset α) :
    (T ∩ B).card = ∑ t ∈ T, (if t ∈ B then 1 else 0) := by
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter]

/-- Four elements `z₁ ∈ Zᵢ`, `u ∈ Uᵢ*`, `z₂ ∈ Zⱼ`, `v ∈ Uⱼ*` are pairwise non-parallel. -/
private lemma sE_nonpar {L : Finset (Finset α)} (hL : MinCE L) {Zi Zj : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj) {u v z1 z2 : α}
    (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (hz1 : z1 ∈ Zi) (hz2 : z2 ∈ Zj) :
    ∀ x ∈ ({z1, u, z2, v} : Finset α), ∀ y ∈ ({z1, u, z2, v} : Finset α), x ≠ y →
      y ∉ point L x := by
  have hc := hL.clutter
  have hb := hL.binary
  have hz1Z := sE_blk_sub hL hZi hz1
  have hz2Z := sE_blk_sub hL hZj hz2
  have hug := (sE_U hu).1
  have hvg := (sE_U hv).1
  have huZ := (sE_U hu).2.1
  have hvZ := (sE_U hv).2.1
  have hsym : ∀ x y, x ∈ ground L → y ∈ point L x → x ∈ point L y :=
    fun x y hx hy => mem_point_comm hc hb hx hy
  have hdisj := sE_blk_disj hL hZi hZj hij
  have f1 : z2 ∉ point L z1 := by
    intro h
    have : z2 ∈ Zblock L z1 := Finset.mem_union_left _ h
    rw [sE_blk_eq hL hZi hz1] at this
    exact Finset.disjoint_left.mp hdisj this hz2
  have f1' : z1 ∉ point L z2 := fun h => f1 (hsym _ _ (sE_zset_ground hz2Z) h)
  have f2 : u ∉ point L z1 := sE_notpt hL hz1Z huZ
  have f2' : z1 ∉ point L u := fun h => f2 (hsym _ _ hug h)
  have f3 : v ∉ point L z1 := sE_notpt hL hz1Z hvZ
  have f3' : z1 ∉ point L v := fun h => f3 (hsym _ _ hvg h)
  have f4 : u ∉ point L z2 := sE_notpt hL hz2Z huZ
  have f4' : z2 ∉ point L u := fun h => f4 (hsym _ _ hug h)
  have f5 : v ∉ point L z2 := sE_notpt hL hz2Z hvZ
  have f5' : z2 ∉ point L v := fun h => f5 (hsym _ _ hvg h)
  have f6 : v ∉ point L u := sE_U_ne hL hZi hZj hij hu hv
  have f6' : u ∉ point L v := sE_U_ne hL hZj hZi (Ne.symm hij) hv hu
  intro x hx y hy hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | assumption

/-- The `m`-computation: if `w = 1 + d` on `E(L)` and the support of `d` contains no two
parallel elements, then `m_w(L) = m(L) + 2 ∑ d(a)|⟨a⟩| + ∑ d(a)²`. -/
private lemma sE_mW {L : Finset (Finset α)} (hL : MinCE L) (w : α → ℕ) (d : α → ℤ)
    (hw : ∀ a ∈ ground L, (w a : ℤ) = 1 + d a)
    (hd : ∀ a ∈ ground L, ∀ b ∈ point L a, d a ≠ 0 → d b ≠ 0 → a = b) :
    (mW L w : ℤ) = (msum L : ℤ) + 2 * ∑ a ∈ ground L, d a * ((point L a).card : ℤ) +
      ∑ a ∈ ground L, d a ^ 2 := by
  have hc := hL.clutter
  have hb := hL.binary
  set G := ground L with hG
  have hPG : ∀ a ∈ G, point L a ⊆ G := fun a ha => point_subset_ground ha
  -- D a = ∑_{b ∈ ⟨a⟩} d b
  have hDa : ∀ a ∈ G, d a * ∑ b ∈ point L a, d b = d a ^ 2 := by
    intro a ha
    by_cases h0 : d a = 0
    · simp [h0]
    · rw [Finset.sum_eq_single_of_mem a (mem_point_self L a)]
      · ring
      · intro b hbP hba
        by_contra hdb
        exact hba (hd a ha b hbP h0 hdb).symm
  have hswap : ∑ a ∈ G, ∑ b ∈ point L a, d b = ∑ b ∈ G, d b * ((point L b).card : ℤ) := by
    have e1 : ∀ a ∈ G, ∑ b ∈ point L a, d b = ∑ b ∈ G, if b ∈ point L a then d b else 0 := by
      intro a ha
      rw [← Finset.sum_filter]
      congr 1
      ext b
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hPG a ha h, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b hbG => ?_)
    have hfil : G.filter (fun a => b ∈ point L a) = point L b := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨haG, h⟩; exact mem_point_comm hc hb haG h
      · intro h; exact ⟨hPG b hbG h, mem_point_comm hc hb hbG h⟩
    rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul, mul_comm]
  unfold mW msum
  rw [← hG]
  push_cast
  have e2 : ∀ a ∈ G, (w a : ℤ) * ∑ b ∈ point L a, (w b : ℤ) =
      ((point L a).card : ℤ) + ∑ b ∈ point L a, d b + d a * ((point L a).card : ℤ) +
        d a ^ 2 := by
    intro a ha
    have : ∑ b ∈ point L a, (w b : ℤ) = ∑ b ∈ point L a, (1 + d b) :=
      Finset.sum_congr rfl (fun b hb' => hw b (hPG a ha hb'))
    rw [this, Finset.sum_add_distrib, hw a ha, ← hDa a ha]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hswap]
  ring

/-- The core of (5.24), assuming `xᵢ` was chosen with `|⟨zⱼ⟩| − |⟨uⱼ⟩| ≤ |⟨xᵢ⟩| − |⟨uᵢ⟩|`. -/
private lemma sE_core24 {L : Finset (Finset α)} (hL : MinCE L)
    {Zi Zj : Finset α} (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    {u v xi : α} (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v)
    (hxi : xi ∈ Zi)
    (hmax : ∀ z ∈ Zj, (point L z).card + (point L u).card ≤
      (point L xi).card + (point L v).card) :
    ∃ xj ∈ Zj, IsCircuit L {xi, u, xj, v} := by
  have hxiZ := sE_blk_sub hL hZi hxi
  have h1 : u ≠ xi := fun h => (sE_U hu).2.1 (h ▸ hxiZ)
  have h2 : u ≠ v := fun h => sE_U_ne hL hZi hZj hij hu hv (h ▸ mem_point_self L u)
  have h3 : xi ≠ v := fun h => (sE_U hv).2.1 (h ▸ hxiZ)
  have hug := (sE_U hu).1
  have hvg := (sE_U hv).1
  have hxig := sE_zset_ground hxiZ
  have hdisj := sE_blk_disj hL hZi hZj hij
  obtain ⟨htw, yj, hyj, hyjB⟩ := claim_5_22 L hL Zi Zj hZi hZj hij u v xi hu hv huv hxi
  change tauW L (sE_w u xi v) = tau L at htw
  change ∀ B ∈ blocker L, yj ∈ B → ∑ a ∈ B, sE_w u xi v a ≠ tau L at hyjB
  have hyjZ := sE_blk_sub hL hZj hyj
  have hyjg := sE_zset_ground hyjZ
  have h4 : yj ≠ u := fun h => (sE_U hu).2.1 (h ▸ hyjZ)
  have h5 : yj ≠ v := fun h => (sE_U hv).2.1 (h ▸ hyjZ)
  have h6 : yj ≠ xi := fun h => Finset.disjoint_left.mp hdisj (h ▸ hxi) hyj
  -- the weight w'' : delete u, yj; replicate xi, v
  let w2 : α → ℕ := fun a => if a = u ∨ a = yj then 0 else if a = xi ∨ a = v then 2 else 1
  have hrel : ∀ B : Finset α, ∑ a ∈ B, w2 a + (if yj ∈ B then 1 else 0) =
      ∑ a ∈ B, sE_w u xi v a := by
    intro B
    rw [← sE_ind B yj, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [w2, sE_w]
    by_cases ha : a = yj
    · simp [ha, h4, h5, h6]
    · simp [ha]
  have hw_ge : ∀ B ∈ blocker L, tau L ≤ ∑ a ∈ B, sE_w u xi v a := by
    intro B hB; rw [← htw]; exact tauW_le _ hB
  have hw2_ge : ∀ B ∈ blocker L, tau L ≤ ∑ a ∈ B, w2 a := by
    intro B hB
    have h := hrel B
    have hg := hw_ge B hB
    by_cases hyB : yj ∈ B
    · have hne := hyjB B hB hyB
      rw [if_pos hyB] at h
      omega
    · rw [if_neg hyB] at h; omega
  -- the special member through yj
  have hyju : ¬ Arrow L yj u := by
    intro h
    exact Finset.disjoint_left.mp hdisj ((sE_arrow_U hu hyjZ).mp h) hyj
  obtain ⟨By, hBy, hyBy, huBy⟩ := sE_sep hyjg hug (sE_notpt hL hyjZ (sE_U hu).2.1) hyju
  obtain ⟨hByb, hByc⟩ := mem_mb.mp hBy
  have hvBy : v ∈ By := ((sE_arrow_U hv hyjZ).mpr hyj).2.2.1 By hBy hyBy
  have hZjBy : Zj ⊆ By := sE_blk_mb hL hZj hBy hyj hyBy
  have hxiBy : xi ∉ By := fun h => huBy (((sE_arrow_U hu hxiZ).mpr hxi).2.2.1 By hBy h)
  have hBy_w : ∑ a ∈ By, w2 a = tau L := by
    have h := hrel By
    have hs := sE_w_sum By h1 h2 h3
    rw [if_pos hyBy] at h
    rw [if_neg huBy, if_neg hxiBy, if_pos hvBy] at hs
    omega
  have htw2 : tauW L w2 = tau L := by
    apply le_antisymm
    · rw [← hBy_w]; exact tauW_le _ hByb
    · obtain ⟨B, hB, hBeq⟩ := exists_tauW w2 ⟨By, hByb⟩
      rw [← hBeq]; exact hw2_ge B hB
  have hcrit : CritW L w2 := by
    intro a ha hpos
    rw [htw2]
    have hau : a ≠ u := by rintro rfl; simp [w2] at hpos
    have hay : a ≠ yj := by rintro rfl; simp [w2] at hpos
    by_cases haj : a ∈ Zj
    · exact ⟨By, hByb, hZjBy haj, hBy_w⟩
    · obtain ⟨B, hB, haB, hBw⟩ := sE_cover hL hZi hZj hij hu hv huv hxi a ha haj
      have hyB : yj ∉ B := fun h => hyjB B hB h hBw
      refine ⟨B, hB, haB, ?_⟩
      have h := hrel B
      rw [if_neg hyB] at h
      omega
  have hsum : ∑ a ∈ ground L, w2 a = (ground L).card := by
    have h := hrel (ground L)
    have hs := sE_w_sum (ground L) h1 h2 h3
    rw [if_pos hyjg] at h
    rw [if_pos hug, if_pos hxig, if_pos hvg] at hs
    omega
  -- m computation
  have hnp4 := sE_nonpar hL hZi hZj hij hu hv hxi hyj
  let d : α → ℤ := fun a => (if a = xi then 1 else 0) + (if a = v then 1 else 0) -
    (if a = u then 1 else 0) - (if a = yj then 1 else 0)
  have hwd : ∀ a ∈ ground L, (w2 a : ℤ) = 1 + d a := by
    intro a _
    simp only [w2, d]
    by_cases ha : a = u
    · subst ha; simp [h1, h2, h4.symm]
    · by_cases hb : a = yj
      · subst hb; simp [h4, h5, h6]
      · by_cases hc : a = xi
        · subst hc; simp [h3, h6.symm, h1.symm]
        · by_cases hd : a = v
          · subst hd; simp [h3.symm, h5.symm, h2.symm]
          · simp [ha, hb, hc, hd]
  have hdsupp : ∀ a, d a ≠ 0 → a ∈ ({xi, u, yj, v} : Finset α) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hn
    push Not at hn
    apply ha
    simp [d, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]
  have hdd : ∀ a ∈ ground L, ∀ b ∈ point L a, d a ≠ 0 → d b ≠ 0 → a = b := by
    intro a _ b hb hda hdb
    by_contra hab
    exact hnp4 a (hdsupp a hda) b (hdsupp b hdb) hab hb
  have hm := sE_mW hL w2 d hwd hdd
  have hlin : ∑ a ∈ ground L, d a * ((point L a).card : ℤ) =
      (point L xi).card + (point L v).card - (point L u).card - (point L yj).card := by
    simp only [d, sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', hxig, hvg, hug, hyjg, if_true]
  have hsq : ∑ a ∈ ground L, d a ^ 2 = 4 := by
    have hpt : ∀ a, d a ^ 2 = (if a = xi then 1 else 0) + (if a = v then 1 else 0) +
        (if a = u then 1 else 0) + (if a = yj then 1 else 0) := by
      intro a
      simp only [d]
      by_cases ha : a = u
      · subst ha; simp [h1, h2, h4.symm]
      · by_cases hb : a = yj
        · subst hb; simp [h4, h5, h6]
        · by_cases hc : a = xi
          · subst hc; simp [h3, h6.symm, h1.symm]
          · by_cases hd : a = v
            · subst hd; simp [h3.symm, h5.symm, h2.symm]
            · simp [ha, hb, hc, hd]
    rw [Finset.sum_congr rfl (fun a _ => hpt a)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hxig, hvg, hug, hyjg, if_true]
    norm_num
  have hmx := hmax yj hyj
  have hmgt : msum L < mW L w2 := by
    have : (msum L : ℤ) < (mW L w2 : ℤ) := by
      rw [hm, hlin, hsq]
      have : ((point L yj).card : ℤ) + (point L u).card ≤ (point L xi).card + (point L v).card := by
        exact_mod_cast hmx
      linarith
    exact_mod_cast this
  have hp := hL.m_max w2 htw2 hcrit hsum hmgt
  have hpar := parity_of_packsW hL.binary hp hcrit
  rw [htw2] at hpar
  -- the partner xj of yj
  obtain ⟨xj, hxj, hxjZ, hxjyj, -⟩ := sE_partner hL hZj hyj
  have h13 := claim_5_13 L hL xj yj hxjZ hyjZ hxjyj
  have h7 : xj ≠ yj := fun h => arrow_irrefl L xj (h ▸ hxjyj)
  have hnp := sE_nonpar hL hZi hZj hij hu hv hxi hxj
  refine ⟨xj, hxj, ?_⟩
  have hxjZ' := hxjZ
  have h8 : xj ≠ u := fun h => (sE_U hu).2.1 (h ▸ hxjZ)
  have h9 : xj ≠ v := fun h => (sE_U hv).2.1 (h ▸ hxjZ)
  have h10 : xj ≠ xi := fun h => Finset.disjoint_left.mp hdisj (h ▸ hxi) hxj
  have hcyc : IsCycle L {xi, u, xj, v} := by
    refine ⟨?_, fun B hB => ?_⟩
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hxig
      · exact hug
      · exact sE_zset_ground hxjZ
      · exact hvg
    · have hA := hpar B hB
      have hB2 := h13 B hB
      have e1 : B.filter (fun a => Odd (w2 a)) = B \ {xi, u, yj, v} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton, w2]
        by_cases ha : a = u
        · simp [ha]
        · by_cases hb : a = yj
          · simp [hb]
          · by_cases hc : a = xi
            · simp [hc, h1.symm, h6.symm, Nat.odd_iff]
            · by_cases hd : a = v
              · simp [hd, h2.symm, h5.symm, h3.symm, Nat.odd_iff]
              · simp [ha, hb, hc, hd]
      rw [e1] at hA
      have c1 := Finset.card_sdiff_add_card_inter B ({xi, u, yj, v} : Finset α)
      have c2 := Finset.card_sdiff_add_card_inter B ({xj, yj} : Finset α)
      rw [Finset.inter_comm B, sE_card_inter] at c1 c2
      rw [sE_card_inter]
      rw [Finset.sum_insert (by simp [h1.symm, h6.symm, h3]),
        Finset.sum_insert (by simp [h4.symm, h2]), Finset.sum_insert (by simp [h5]),
        Finset.sum_singleton] at c1
      rw [Finset.sum_insert (by simp [h7]), Finset.sum_singleton] at c2
      rw [Finset.sum_insert (by simp [h1.symm, h10.symm, h3]),
        Finset.sum_insert (by simp [h8.symm, h2]), Finset.sum_insert (by simp [h9]),
        Finset.sum_singleton]
      rw [Nat.even_iff]
      split_ifs at c1 c2 ⊢ <;> omega
  have hne : ({xi, u, xj, v} : Finset α).Nonempty := ⟨xi, by simp⟩
  have hcard : ({xi, u, xj, v} : Finset α).card ≤ 5 := by
    have := Finset.card_le_four (a := xi) (b := u) (c := xj) (d := v)
    omega
  exact isCircuit_of_isCycle_small hL.clutter hL.binary hcyc hne hcard hnp

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v)
    (hvu : Imp L Zj v u) :
    ∃ xi ∈ Zi, ∃ xj ∈ Zj, IsCircuit L {xi, u, xj, v} := by
  obtain ⟨xi, hxi, hxmax⟩ := Finset.exists_max_image Zi (fun x => (point L x).card)
    (sE_blk_nonempty hZi)
  obtain ⟨xj, hxj, hxjmax⟩ := Finset.exists_max_image Zj (fun x => (point L x).card)
    (sE_blk_nonempty hZj)
  by_cases hcase : (point L xj).card + (point L u).card ≤ (point L xi).card + (point L v).card
  · obtain ⟨xj', hxj', hC⟩ := sE_core24 hL hZi hZj hij hu hv huv hxi (fun z hz => by
      have := hxjmax z hz; omega)
    exact ⟨xi, hxi, xj', hxj', hC⟩
  · obtain ⟨xi', hxi', hC⟩ := sE_core24 hL hZj hZi (Ne.symm hij) hv hu hvu hxj (fun z hz => by
      have := hxmax z hz; omega)
    refine ⟨xi', hxi', xj, hxj, ?_⟩
    have he : ({xi', u, xj, v} : Finset α) = {xj, v, xi', u} := by
      ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he]; exact hC

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v)
    (hvu : Imp L Zj v u) :
    ∃ xi ∈ Zi, ∃ xj ∈ Zj, IsCircuit L {xi, u, xj, v} := by
  exact SeymourMFMC.Binary.solution_inner L hL Zi Zj hZi hZj hij u v hu hv huv hvu
