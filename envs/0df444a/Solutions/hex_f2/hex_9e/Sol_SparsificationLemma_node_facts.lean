-- Prove2me | solution 1 for SparsificationLemma.node_facts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:24:40.985925+00:00
-- url     : https://prove2.me/submissions/2bf3afae-8370-4555-9630-1c656a0f68fe

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7a.hex_6a.Def_SparsificationLemma_StepSparsifyDefs
import Definitions.hex_8f.hex_91.Def_SparsificationLemma_Iface
import Definitions.hex_9c.hex_7f.Def_SparsificationLemma_Shrink
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_95.hex_51.Def_SparsificationLemma_Nodes
import Theorems.hex_05.hex_5a.Thm_SparsificationLemma_forall_nodesOf
import Theorems.hex_3e.hex_d6.Thm_CountKSat_ProgC_pick_spec
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_63.hex_93.Thm_Groundwork_TM_beq_LR
import Theorems.hex_70.hex_73.Thm_Groundwork_TM_beq_RL
import Theorems.hex_19.hex_94.Thm_Groundwork_TM_beq_bL
import Theorems.hex_df.hex_01.Thm_Groundwork_TM_beq_bR
import Theorems.hex_e0.hex_f7.Thm_Groundwork_TM_length_mirror
import Theorems.hex_36.hex_f5.Thm_Groundwork_TM_st4_cnt
import Theorems.hex_f8.hex_6c.Thm_Groundwork_TM_st4_src
import Theorems.hex_f3.hex_a3.Thm_Groundwork_TM_st4_t1
import Theorems.hex_74.hex_94.Thm_Groundwork_TM_st4_t2
import Theorems.hex_4b.hex_17.Thm_Groundwork_TM_st_a
import Theorems.hex_68.hex_c2.Thm_Groundwork_TM_st_b
import Theorems.hex_90.hex_2a.Thm_Groundwork_TM_st_cnt
import Theorems.hex_d9.hex_56.Thm_Groundwork_TM_st_main
import Theorems.hex_7c.hex_f2.Thm_Groundwork_TM_upd4_cnt
import Theorems.hex_53.hex_c1.Thm_Groundwork_TM_upd4_src
import Theorems.hex_82.hex_28.Thm_Groundwork_TM_upd4_t1
import Theorems.hex_d2.hex_7d.Thm_Groundwork_TM_upd4_t2
import Theorems.hex_07.hex_ae.Thm_Groundwork_TM_upd_a
import Theorems.hex_88.hex_98.Thm_Groundwork_TM_upd_b
import Theorems.hex_d5.hex_c4.Thm_Groundwork_TM_upd_main
import Theorems.hex_a6.hex_56.Thm_Groundwork_TM_update_withIO
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
import Theorems.hex_ad.hex_2f.Thm_Groundwork_size_bool
import Theorems.hex_55.hex_28.Thm_Groundwork_size_inl
import Theorems.hex_f0.hex_c4.Thm_Groundwork_size_inr
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
import Theorems.hex_53.hex_6b.Thm_Groundwork_size_list
import Theorems.hex_6a.hex_ca.Thm_Groundwork_size_nat
import Theorems.hex_c3.hex_ba.Thm_Groundwork_size_none
import Theorems.hex_4a.hex_26.Thm_Groundwork_size_prod
import Theorems.hex_96.hex_2b.Thm_Groundwork_size_some
import Theorems.hex_88.hex_ee.Thm_Groundwork_size_unit
import Theorems.hex_eb.hex_4b.Thm_SparsificationLemma_Bound_bound
import Theorems.hex_81.hex_18.Thm_SparsificationLemma_Gen_length_rootP_le
import Theorems.hex_e6.hex_c2.Thm_SparsificationLemma_Gen_ok_of
import Theorems.hex_f3.hex_25.Thm_SparsificationLemma_Shrink_length_step_le
import Theorems.hex_63.hex_32.Thm_SparsificationLemma_stIfaceC
import Theorems.hex_19.hex_cc.Thm_UniformInK_Bound_bound
import Theorems.hex_09.hex_f6.Thm_WidthK_Node_bound
import Theorems.hex_1c.hex_5d.Thm_WidthK_ProgMain_G_step
import Theorems.hex_a9.hex_a5.Thm_WidthK_ProgMain_mem_toFin
import Theorems.hex_0f.hex_82.Thm_WidthK_Refine_mem_toFin
import Theorems.hex_7e.hex_91.Thm_WidthK_Refine_stRefines
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local simp] Groundwork.Host.upd_none
attribute [local simp] Groundwork.Host.withIO_none
attribute [local simp] Groundwork.Host.withIO_some
attribute [local simp] Groundwork.TM.beq_LR
attribute [local simp] Groundwork.TM.beq_RL
attribute [local simp] Groundwork.TM.beq_bL
attribute [local simp] Groundwork.TM.beq_bR
attribute [local simp] Groundwork.TM.length_mirror
attribute [local simp] Groundwork.TM.st4_cnt
attribute [local simp] Groundwork.TM.st4_src
attribute [local simp] Groundwork.TM.st4_t1
attribute [local simp] Groundwork.TM.st4_t2
attribute [local simp] Groundwork.TM.st_a
attribute [local simp] Groundwork.TM.st_b
attribute [local simp] Groundwork.TM.st_cnt
attribute [local simp] Groundwork.TM.st_main
attribute [local simp] Groundwork.TM.upd4_cnt
attribute [local simp] Groundwork.TM.upd4_src
attribute [local simp] Groundwork.TM.upd4_t1
attribute [local simp] Groundwork.TM.upd4_t2
attribute [local simp] Groundwork.TM.upd_a
attribute [local simp] Groundwork.TM.upd_b
attribute [local simp] Groundwork.TM.upd_main
attribute [local simp] Groundwork.TM.update_withIO
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words
attribute [local simp] Groundwork.size_bool
attribute [local simp] Groundwork.size_inl
attribute [local simp] Groundwork.size_inr
attribute [local simp] Groundwork.size_int
attribute [local simp] Groundwork.size_list
attribute [local simp] Groundwork.size_nat
attribute [local simp] Groundwork.size_none
attribute [local simp] Groundwork.size_prod
attribute [local simp] Groundwork.size_some
attribute [local simp] Groundwork.size_unit



set_option autoImplicit false
section
section
open SparsificationLemma
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate UniformInK
namespace SparsificationLemma
theorem _root_.solution {k τ n : ℕ} {θ β : ℕ → ℕ} {ψ : PFml} (hT : ThrC k τ θ β) (hψ : IsKCNF k n ψ) (D : ℕ) :
    ∀ x ∈ nodesOf (stepC θ k) D (root ψ), NF x.1 ∧ Reduced (toFin x.1) ∧ IsKCNF k n x.1 ∧ x.1.length ≤ ψ.length ∧ (∀ C ∈ x.2, ∃ l, C = [l] ∧ l.1 < n) ∧
      x.2.length * τ ≤ k * ((k - 1) * n) := by
  have hθ : ∀ i, 1 ≤ θ i := hT.pos
  have hI := stIfaceC k τ n _ θ β hT (le_refl _)
  have hR := Refine.stRefines θ k hθ
  have hOk := Gen.ok_of hψ
  have hψ' : ∀ C ∈ ψ, C.length ≤ k ∧ ∀ l ∈ C, l.1 < n := fun C hC => (hψ C hC).2
  have key := forall_nodesOf (stepC θ k)
    (I := fun x => (∃ p t, ProgMain.G (fun F₀ F p t => ProgMain.Ok k n F₀ ∧ NodeU θ k τ F₀ F p t) ψ x.1 p t ∧ x.2.length * τ ≤ k * t) ∧ x.1.length ≤ ψ.length ∧
      ∀ C ∈ x.2, ∃ l, C = [l] ∧ l.1 < n) (by
      rintro s l h ⟨⟨p, t, hG, hlt⟩, hlen, hside⟩ hst
      obtain ⟨⟨H, P⟩, hp, he⟩ := Option.map_eq_some_iff.1 hst
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hK : stepK θ k s.1 = some (addP [H] s.1, addP P s.1) := by simp [stepK, hp]
      obtain ⟨g1, g2⟩ := ProgMain.G_step hI hR ψ s.1 p t _ _ hG hK
      obtain ⟨-, N, a, hh, hInv, -⟩ := hG.2.2
      obtain ⟨l1, l2⟩ := Shrink.length_step_le hθ hG.1 hInv.red hst
      obtain ⟨hHk, hHn⟩ := ProgC.pick_spec hθ hI hR hψ' hG hp
      refine ⟨⟨⟨_, _, g1, hlt⟩, l1.trans hlen, hside⟩, ⟨⟨_, _, g2, ?_⟩, l2.trans hlen, fun C hC => ?_⟩⟩
      · show (negU H ++ s.2).length * τ ≤ k * (t + τ)
        rw [List.length_append, negU, List.length_map, Nat.add_mul, Nat.mul_add]
        have := Nat.mul_le_mul_right τ hHk
        omega
      · rcases List.mem_append.1 hC with hC | hC
        · obtain ⟨ω, hω, rfl⟩ := List.mem_map.1 hC
          exact ⟨_, rfl, hHn ω hω⟩
        · exact hside C hC) D (root ψ)
    ⟨⟨0, 0, ⟨hR.nf_root ψ, show ProgMain.Ok k n (toFin ψ) ∧ NodeU θ k τ (toFin ψ) (toFin (rootP ψ)) 0 0 by rw [hR.toFin_root]; exact hI.root _ hOk⟩, by simp [root]⟩,
      Gen.length_rootP_le ψ, by simp [root]⟩
  intro x hx
  obtain ⟨⟨p, t, hG, hlt⟩, hlen, hside⟩ := key x hx
  have hb := (hI.bound _ _ _ _ hG.2).2
  obtain ⟨hnf, hok, hsub, N, a, hh, hInv, -⟩ := hG
  refine ⟨hnf, hInv.red, fun C hC => ?_, hlen, hside, hlt.trans (Nat.mul_le_mul_left _ hb)⟩
  obtain ⟨C', hC', hs, hne⟩ := hsub _ (ProgMain.mem_toFin.2 ⟨C, hC, rfl⟩)
  obtain ⟨b1, b2, b3⟩ := hok C' hC'
  refine ⟨(List.toFinset_nonempty_iff C).1 (hne b2), ?_, fun l hl => ?_⟩
  · rw [← List.toFinset_card_of_nodup (hnf.1 C hC)]
    exact (card_le_card hs).trans b3
  · have := b1 (hs (List.mem_toFinset.2 hl))
    rw [ProgMain.litsBelow, Finset.mem_product, Finset.mem_range] at this
    exact this.1
end SparsificationLemma
