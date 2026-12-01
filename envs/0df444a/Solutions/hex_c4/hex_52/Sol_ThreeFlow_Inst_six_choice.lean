-- Prove2me | solution 1 for ThreeFlow.Inst.six_choice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:41:00.8391+00:00
-- url     : https://prove2.me/submissions/d3e9e1db-642e-4327-a24c-519c28a39a45

module
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Theorems.hex_a6.hex_b5.Thm_ThreeFlow_bs_sdiff
public import Theorems.hex_3d.hex_1c.Thm_ThreeFlow_Inst_other_mem_W
public import Theorems.hex_eb.hex_a8.Thm_ThreeFlow_Inst_six_misses_le_one
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_72.hex_22.Thm_ThreeFlow_cut_card_submod
public import Theorems.hex_90.hex_b0.Thm_ThreeFlow_ebtw_comm
public import Theorems.hex_fe.hex_f6.Thm_ThreeFlow_ends_other
public import Theorems.hex_1a.hex_66.Thm_ThreeFlow_family_card_le
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z
attribute [local simp] ThreeFlow.Inst.forty_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
variable (hI : I.Good) (hR : I.NoTight) (hdig : I.NoDigon) {x : V} (hx : x ∈ I.W)
  (hdx : I.d {x} = 6) (hβx : I.β x = -1) (hN : (wEdges I x).card = 5)
include hI hR hdig hx hdx hβx hN
namespace ThreeFlow.Inst
theorem _root_.solution (hdW : I.d I.W = 5) (hbW : I.bs I.W = 1) :
    ∃ q ∈ wEdges I x, ∀ A ⊆ I.W, x ∈ A → other I.M x q ∉ A → 2 ≤ A.card → A ≠ I.W →
      ¬ (I.d A = 6 ∧ I.bs A = 0) := by
  by_contra hcon
  push Not at hcon
  choose! A hA using hcon
  set N := wEdges I x
  have hNcut : ∀ q ∈ N, q ∈ I.M.cut {x} := fun q hq => (mem_filter.mp hq).1
  have hNW : ∀ q ∈ N, other I.M x q ∈ I.W := fun q hq =>
    other_mem_W hI (hNcut q hq) (mem_filter.mp hq).2
  have hNx : ∀ q ∈ N, other I.M x q ≠ x := fun q hq => (ends_other (hNcut q hq)).2
  have hmiss : ∀ q ∈ N, ∀ q' ∈ N, q' ≠ q → other I.M x q' ∈ A q := by
    intro q hq q' hq' hne
    by_contra hnot
    obtain ⟨hAW, hxA, hqA, h2, hAne, hd, hb⟩ := hA q hq
    have := six_misses_le_one hI hR hdig hx hdx hβx hN hAW hxA h2 hAne hd hb
    rw [card_le_one] at this
    exact hne (this q' (mem_filter.mpr ⟨hq', hnot⟩) q (mem_filter.mpr ⟨hq, hqA⟩))
  have hthird : ∀ q ∈ N, ∀ q' ∈ N, ∃ r ∈ N, r ≠ q ∧ r ≠ q' := by
    intro q _ q' _
    have : 0 < ((N.erase q).erase q').card := by
      have h3 := pred_card_le_card_erase (s := N) (a := q)
      have h4 := pred_card_le_card_erase (s := N.erase q) (a := q')
      omega
    obtain ⟨r, hr⟩ := card_pos.mp this
    exact ⟨r, mem_of_mem_erase (mem_of_mem_erase hr), ne_of_mem_erase (mem_of_mem_erase hr),
      ne_of_mem_erase hr⟩
  -- the intersection of two of the sets
  have hinter : ∀ q ∈ N, ∀ q' ∈ N, q ≠ q' → 2 ≤ (A q ∩ A q').card ∧ A q ∩ A q' ⊆ I.W ∧
      A q ∩ A q' ≠ I.W ∧ x ∈ A q ∩ A q' := by
    intro q hq q' hq' hne
    obtain ⟨hAW, hxA, -⟩ := hA q hq
    obtain ⟨-, hxA', -⟩ := hA q' hq'
    obtain ⟨r, hr, hrq, hrq'⟩ := hthird q hq q' hq'
    refine ⟨one_lt_card.mpr ⟨x, mem_inter.mpr ⟨hxA, hxA'⟩, other I.M x r,
      mem_inter.mpr ⟨hmiss q hq r hr hrq, hmiss q' hq' r hr hrq'⟩, Ne.symm (hNx r hr)⟩,
      inter_subset_left.trans hAW, fun h => ?_, mem_inter.mpr ⟨hxA, hxA'⟩⟩
    have := hNW q hq
    rw [← h] at this
    exact (hA q hq).2.2.1 (mem_inter.mp this).1
  have hU : ∀ q ∈ N, ∀ q' ∈ N, q ≠ q' → A q ∪ A q' = I.W := by
    intro q hq q' hq' hne
    by_contra hUne
    obtain ⟨hAW, hxA, hqA, h2, hAne, hd, hb⟩ := hA q hq
    obtain ⟨hAW', hxA', hqA', h2', hAne', hd', hb'⟩ := hA q' hq'
    obtain ⟨hc, hPW, hPne, hxP⟩ := hinter q hq q' hq' hne
    have hUW : A q ∪ A q' ⊆ I.W := union_subset hAW hAW'
    have hUc : 2 ≤ (A q ∪ A q').card := h2.trans (card_le_card subset_union_left)
    have r1 := hR _ hPW hc hPne
    have r2 := hR _ hUW hUc hUne
    have hsub := cut_card_submod I.M (A q) (A q')
    have hbs : I.bs (A q ∩ A q') + I.bs (A q ∪ A q') = I.bs (A q) + I.bs (A q') := by
      simp only [bs]
      rw [add_comm, sum_union_inter]
    simp only [d] at hd hd' r1 r2
    rw [hd, hd'] at hsub
    have hP6 : (I.M.cut (A q ∩ A q')).card = 6 := by
      rcases r1 with h | ⟨h, -⟩ | ⟨h, -⟩ <;> rcases r2 with h' | ⟨h', -⟩ | ⟨h', -⟩ <;> omega
    have hU6 : (I.M.cut (A q ∪ A q')).card = 6 := by
      rcases r2 with h' | ⟨h', -⟩ | ⟨h', -⟩ <;> omega
    rw [hP6] at r1
    rw [hU6] at r2
    have hb1 : I.bs (A q ∩ A q') = 0 := by
      rcases r1 with h | ⟨-, h⟩ | ⟨h, -⟩
      · omega
      · exact h
      · omega
    have := six_misses_le_one hI hR hdig hx hdx hβx hN hPW hxP hc hPne hP6 hb1
    rw [card_le_one] at this
    exact hne (this q (mem_filter.mpr ⟨hq, fun h => hqA (mem_inter.mp h).1⟩) q'
      (mem_filter.mpr ⟨hq', fun h => hqA' (mem_inter.mp h).2⟩))
  have hE : ∀ q ∈ N, ∀ q' ∈ N, q ≠ q' → ebtw I.M (I.W \ A q) (I.W \ A q') = 0 := by
    intro q hq q' hq' hne
    obtain ⟨hAW, -, -, -, -, hd, -⟩ := hA q hq
    obtain ⟨hAW', -, -, -, -, hd', -⟩ := hA q' hq'
    obtain ⟨hc, hPW, hPne, -⟩ := hinter q hq q' hq' hne
    have r1 := hR _ hPW hc hPne
    have hsub := cut_card_submod I.M (A q) (A q')
    have hun := hU q hq q' hq' hne
    rw [hun] at hsub
    have h1 : A q \ A q' = I.W \ A q' := by
      ext w
      simp only [mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hAW h1, h2⟩
      · rintro ⟨h1, h2⟩
        rw [← hun, mem_union] at h1
        exact ⟨h1.resolve_right h2, h2⟩
    have h2 : A q' \ A q = I.W \ A q := by
      ext w
      simp only [mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hAW' h1, h2⟩
      · rintro ⟨h1, h2⟩
        rw [← hun, mem_union] at h1
        exact ⟨h1.resolve_left h2, h2⟩
    rw [h1, h2] at hsub
    simp only [d] at hd hd' hdW r1
    rw [hd, hd', hdW] at hsub
    rw [ebtw_comm]
    rcases r1 with h | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hRq : ∀ q ∈ N, 5 ≤ (I.M.cut (I.W \ A q)).card := by
    intro q hq
    obtain ⟨hAW, hxA, hqA, -, -, -, hb⟩ := hA q hq
    have hc := hI.cuts (I.W \ A q) sdiff_subset ⟨other I.M x q, mem_sdiff.mpr ⟨hNW q hq, hqA⟩⟩
      (fun h => by
        have := hx
        rw [← h, mem_sdiff] at this
        exact this.2 hxA)
    rw [bs_sdiff hAW, hb, hbW, sub_zero] at hc
    simp only [d] at hc
    rcases hc with h | ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · omega
    · exact absurd h (by decide)
  have := family_card_le I.M (by simpa [d] using hdW) A (fun q hq => (hA q hq).1)
    (fun q hq => by simpa [d] using (hA q hq).2.2.2.2.2.1) hU hE hRq
  omega
end ThreeFlow.Inst
