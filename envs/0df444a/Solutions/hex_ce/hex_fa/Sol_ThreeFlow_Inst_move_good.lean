-- Prove2me | solution 1 for ThreeFlow.Inst.move_good
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:21:33.254294+00:00
-- url     : https://prove2.me/submissions/68adb1e6-4544-458c-a148-bcf1b27d4db4

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Theorems.hex_d8.hex_75.Thm_ThreeFlow_cut_card_moveEnd
public import Theorems.hex_09.hex_8b.Thm_ThreeFlow_bd_moveEnd
public import Theorems.hex_06.hex_68.Thm_ThreeFlow_Inst_EdgeUV_move_ends
public import Theorems.hex_26.hex_28.Thm_ThreeFlow_Inst_EdgeUV_kappa_other
public import Theorems.hex_73.hex_19.Thm_ThreeFlow_Inst_EdgeUV_kappa_z
public import Theorems.hex_ec.hex_d0.Thm_ThreeFlow_Inst_EdgeUV_kappa_z_orig
public import Theorems.hex_c0.hex_ba.Thm_ThreeFlow_Inst_EdgeUV_kappa_u_ne
public import Theorems.hex_93.hex_bd.Thm_ThreeFlow_Inst_EdgeUV_not_cut_z
public import Theorems.hex_44.hex_2f.Thm_ThreeFlow_Inst_cut_z_moveEnd
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_35.hex_74.Thm_ThreeFlow_bd_congr_at
public import Theorems.hex_9f.hex_09.Thm_ThreeFlow_chi_eq_one
public import Theorems.hex_7b.hex_e1.Thm_ThreeFlow_chi_eq_zero
public import Theorems.hex_30.hex_c9.Thm_ThreeFlow_cutOK_add_one
public import Theorems.hex_6c.hex_76.Thm_ThreeFlow_cutOK_of_roomy_sub_one
public import Theorems.hex_42.hex_f5.Thm_ThreeFlow_kappa_congr_val
public import Theorems.hex_7f.hex_47.Thm_ThreeFlow_kappa_eq_zero_of_not_mem
public import Theorems.hex_53.hex_82.Thm_ThreeFlow_kappa_ne_zero_of_crosses
public import Theorems.hex_ee.hex_19.Thm_ThreeFlow_rootOK_of_deficient
public import Theorems.hex_c4.hex_42.Thm_ThreeFlow_sum_kappa_of_not_crosses
public import Theorems.hex_8d.hex_f4.Thm_ThreeFlow_sum_univ_kappa
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {e : E} {u v : V} {s : ZMod 3}
namespace ThreeFlow.Inst
theorem _root_.solution (hI : I.Good) (hR : I.NoTight) (h : EdgeUV I e u v) (hs : s ≠ 0)
    (hdef : Deficient (I.d {I.z}) (I.β I.z))
    (hu : CutOK (I.d {u} - 1) (I.β u - kappa I.M (fun _ => s) u e)) :
    (I.move e u s).Good := by
  have hS : ∀ x, x ∉ I.S → kappa (moveEnd I.M e u I.z) (fun _ => s) x e = 0 := by
    intro x hx
    refine kappa_eq_zero_of_not_mem (S := I.S) (fun e' he' => ?_) hx e
    by_cases h' : e' = e
    · subst h'
      have hvS : v ∈ I.S := by
        rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 ▸ (hI.ends e' h.act).2
        · exact h1 ▸ (hI.ends e' h.act).1
      rcases h.move_ends with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h3, h4]
        exact ⟨hI.z_mem, hvS⟩
      · rw [h3, h4]
        exact ⟨hvS, hI.z_mem⟩
    · simp only [moveEnd, Function.update_of_ne h']
      exact hI.ends e' he'
  have hcz := cut_z_moveEnd h
  refine ⟨hI.z_mem, ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' he'
    by_cases h' : e' = e
    · subst h'
      have hvS : v ∈ I.S := by
        rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 ▸ (hI.ends e' h.act).2
        · exact h1 ▸ (hI.ends e' h.act).1
      rcases h.move_ends with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨h3 ▸ hI.z_mem, h4 ▸ hvS⟩
      · exact ⟨h3 ▸ hvS, h4 ▸ hI.z_mem⟩
    · change (moveEnd I.M e u I.z).src e' ∈ I.S ∧ (moveEnd I.M e u I.z).tgt e' ∈ I.S
      simp only [moveEnd, Function.update_of_ne h']
      exact hI.ends e' he'
  · simp only [move]
    rw [hI.β_out x hx, kappa_eq_zero_of_not_mem hI.ends hx, hS x hx]
    ring
  · simp only [move, sum_add_distrib, sum_sub_distrib, hI.sum_β, sum_univ_kappa]
    ring
  · intro e' he'
    change e' ∈ (moveEnd I.M e u I.z).cut {I.z} at he'
    rw [hcz, mem_insert] at he'
    rcases he' with rfl | he'
    · simpa [move] using hs
    · have : e' ≠ e := fun h' => h.not_cut_z (h' ▸ he')
      simpa [move, Function.update_of_ne this] using hI.D_ne e' he'
  · change (moveEnd I.M e u I.z).bd (Function.update I.D e s) I.z = I.β I.z -
      kappa I.M (fun _ => s) I.z e + kappa (moveEnd I.M e u I.z) (fun _ => s) I.z e
    have h1 := bd_moveEnd I.M e u I.z (Function.update I.D e s) I.z
    have h2 : I.M.bd (Function.update I.D e s) I.z = I.M.bd I.D I.z := by
      refine bd_congr_at I.M fun e' he' => ?_
      have : e' ≠ e := fun h' => h.not_cut_z (h' ▸ he')
      rw [Function.update_of_ne this]
    rw [h2, hI.D_bd, h.kappa_z_orig,
      kappa_congr_val (g := Function.update I.D e s) (h := fun _ => s) (by simp)] at h1
    rw [h.kappa_z_orig]
    linear_combination h1
  · change RootOK ((moveEnd I.M e u I.z).cut {I.z}).card (I.β I.z -
      kappa I.M (fun _ => s) I.z e + kappa (moveEnd I.M e u I.z) (fun _ => s) I.z e)
    rw [hcz, card_insert_of_notMem h.not_cut_z, h.kappa_z_orig, h.kappa_z, sub_zero]
    exact rootOK_of_deficient hdef (h.kappa_u_ne hs)
  · intro A hA hne hW
    change CutOK ((moveEnd I.M e u I.z).cut A).card (∑ x ∈ A, (I.β x -
      kappa I.M (fun _ => s) x e + kappa (moveEnd I.M e u I.z) (fun _ => s) x e))
    have hc := cut_card_moveEnd I.M e u I.z A
    rw [sum_add_distrib, sum_sub_distrib]
    have hzA : I.z ∉ A := fun hz => (mem_W.mp (hA hz)).1 rfl
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · -- both ends inside: one more crossing edge
      have h1 : ¬ Crosses I.M A e := by
        rintro ⟨-, hc'⟩
        rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hc' <;> tauto
      have h2 : Crosses (moveEnd I.M e u I.z) A e := by
        refine ⟨h.act, ?_⟩
        rcases h.move_ends with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> tauto
      rw [chi_eq_zero h1, chi_eq_one h2] at hc
      rw [sum_kappa_of_not_crosses h1, sub_zero]
      have h3 := kappa_ne_zero_of_crosses h2 (g := fun _ => s) hs
      have := cutOK_add_one (hI.cuts A hA hne hW) h3
      rwa [show ((moveEnd I.M e u I.z).cut A).card = I.d A + 1 by simp only [d]; omega]
    · -- `u` inside, `v` outside: one crossing edge less
      have h1 : Crosses I.M A e := by
        refine ⟨h.act, ?_⟩
        rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto
      have h2 : ¬ Crosses (moveEnd I.M e u I.z) A e := by
        rintro ⟨-, hc'⟩
        rcases h.move_ends with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] at hc' <;> tauto
      rw [chi_eq_one h1, chi_eq_zero h2] at hc
      rw [sum_kappa_of_not_crosses h2, add_zero]
      have hd : ((moveEnd I.M e u I.z).cut A).card = I.d A - 1 := by simp only [d]; omega
      rw [hd]
      rcases Nat.lt_or_ge A.card 2 with hA1 | hA2
      · have hAu : A = {u} := by
          refine eq_singleton_iff_unique_mem.mpr ⟨huA, fun x hx => ?_⟩
          by_contra hxu
          have : 2 ≤ A.card := one_lt_card.mpr ⟨x, hx, u, huA, hxu⟩
          omega
        subst hAu
        simpa [bs] using hu
      · have hk := kappa_ne_zero_of_crosses h1 (g := fun _ => s) hs
        have := cutOK_of_roomy_sub_one (hR A hA hA2 hW) (neg_ne_zero.mpr hk)
        rwa [← sub_eq_add_neg] at this
    · -- `v` inside, `u` outside: unchanged
      have h1 : Crosses I.M A e := by
        refine ⟨h.act, ?_⟩
        rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto
      have h2 : Crosses (moveEnd I.M e u I.z) A e := by
        refine ⟨h.act, ?_⟩
        rcases h.move_ends with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> tauto
      rw [chi_eq_one h1, chi_eq_one h2] at hc
      have hk : ∑ x ∈ A, kappa (moveEnd I.M e u I.z) (fun _ => s) x e =
          ∑ x ∈ A, kappa I.M (fun _ => s) x e := by
        refine sum_congr rfl fun x hx => h.kappa_other _ (fun hxu => huA (hxu ▸ hx)) ?_
        exact fun hxz => hzA (hxz ▸ hx)
      rw [hk, sub_add_cancel, show ((moveEnd I.M e u I.z).cut A).card = I.d A by
        simp only [d]; omega]
      exact hI.cuts A hA hne hW
    · -- neither end inside: unchanged
      have h1 : ¬ Crosses I.M A e := by
        rintro ⟨-, hc'⟩
        rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hc' <;> tauto
      have h2 : ¬ Crosses (moveEnd I.M e u I.z) A e := by
        rintro ⟨-, hc'⟩
        rcases h.move_ends with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] at hc' <;> tauto
      rw [chi_eq_zero h1, chi_eq_zero h2] at hc
      rw [sum_kappa_of_not_crosses h1, sum_kappa_of_not_crosses h2, sub_zero, add_zero,
        show ((moveEnd I.M e u I.z).cut A).card = I.d A by simp only [d]; omega]
      exact hI.cuts A hA hne hW
end ThreeFlow.Inst
