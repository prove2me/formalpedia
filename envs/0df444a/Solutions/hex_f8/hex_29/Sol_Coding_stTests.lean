-- Prove2me | solution 1 for Coding.stTests
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:28:26.746473+00:00
-- url     : https://prove2.me/submissions/78715c71-bd95-4270-b98d-fe23a4dbf85a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_63.hex_60.Def_Coding_OccMore
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_e3.hex_df.Def_Eight_SecProof_Network
import Definitions.hex_65.hex_b0.Def_Coding_OccTests
import Theorems.hex_f3.hex_c0.Thm_Coding_occOfSlot_injective
import Theorems.hex_66.hex_87.Thm_Coding_exists_occOfSlot
import Theorems.hex_8d.hex_ea.Thm_Coding_nodup_tests
import Theorems.hex_06.hex_30.Thm_Coding_toFinset_tests
import Theorems.hex_2e.hex_5d.Thm_Coding_toFinset_occAll
import Theorems.hex_55.hex_af.Thm_Coding_toFinset_vars
import Theorems.hex_d1.hex_c2.Thm_Coding_length_occIn_le
import Theorems.hex_ec.hex_3d.Thm_Coding_mem_occAll
import Theorems.hex_0d.hex_a4.Thm_Coding_nodup_occIn
import Theorems.hex_cd.hex_a6.Thm_Eight_card_testsOf_add
import Theorems.hex_b5.hex_78.Thm_Eight_card_tests_at_le_two
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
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
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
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
open Coding
open Finset Groundwork Groundwork.Prog Groundwork.Prog.Count Groundwork.SatNet Eight
variable {Φ : Fml}
namespace Coding
theorem _root_.solution : StTests := by
  intro Φ hΦ hC
  have h3 : ∀ C ∈ Φ, C.length ≤ 3 := fun C h => (hC C h).2
  have inj2 : Function.Injective fun t : Slot 1 Φ.length 3 × Slot 1 Φ.length 3 => (occOfSlot t.1, occOfSlot t.2) := by
    rintro ⟨p, q⟩ ⟨p', q'⟩ h
    simp only [Prod.mk.injEq] at h
    rw [occOfSlot_injective h.1, occOfSlot_injective h.2]
  have hnd : (occAll Φ).Nodup := nodup_occIn h3 0 Φ.length
  have hsum : (tests Φ).length + ((occAll Φ).map fun o => (litOf Φ o).1).toFinset.card = (occAll Φ).length := by
    rw [← List.toFinset_card_of_nodup (nodup_tests h3), toFinset_tests h3, card_image_of_injective _ inj2, toFinset_vars,
      ← List.toFinset_card_of_nodup hnd, toFinset_occAll h3, card_image_of_injective _ occOfSlot_injective]
    exact card_testsOf_add h3 (by omega)
  refine ⟨fun o ho => ?_, hsum, ?_⟩
  · obtain ⟨p₀, rfl⟩ := exists_occOfSlot h3 ho
    rw [← List.toFinset_card_of_nodup ((nodup_tests h3).filter _)]
    refine (card_le_card (t := ({t ∈ testsOf Φ 1 Φ.length 3 | t.1 = p₀ ∨ t.2 = p₀} : Finset _).image fun t => (occOfSlot t.1, occOfSlot t.2)) ?_).trans (card_image_le.trans (card_tests_at_le_two p₀))
    intro x hx
    rw [List.mem_toFinset, List.mem_filter] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hx3 := List.mem_toFinset.2 hx1
    rw [toFinset_tests h3] at hx3
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx3
    simp only [Bool.or_eq_true, beq_iff_eq] at hx2
    exact mem_image.2 ⟨t, mem_filter.2 ⟨ht, hx2.imp (fun h => occOfSlot_injective h) fun h => occOfSlot_injective h⟩, rfl⟩
  · have h1 := length_occIn_le h3 0 Φ.length
    have h2 : 0 < ((occAll Φ).map fun o => (litOf Φ o).1).toFinset.card := by
      obtain ⟨C, Φ', rfl⟩ := List.exists_cons_of_ne_nil hΦ
      have h0 : ((0, 0) : ℕ × ℕ) ∈ occAll (C :: Φ') := mem_occAll.2 (List.length_pos_iff.2 (hC C List.mem_cons_self).1)
      exact card_pos.2 ⟨_, List.mem_toFinset.2 (List.mem_map_of_mem h0)⟩
    have h4 : (occAll Φ).length ≤ 3 * Φ.length := h1
    omega
end Coding
