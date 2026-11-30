-- Prove2me | solution 1 for SparsificationLemma.Shrink.length_step_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:00:35.060121+00:00
-- url     : https://prove2.me/submissions/2682e3a8-cd16-4eca-9d6b-aceaf5d1a9bc

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_bd.Def_SparsificationLemma_Defs
import Definitions.hex_97.hex_51.Def_CountKSat_ProgC
import Definitions.hex_ed.hex_33.Def_SparsifyWidthK_SetAlg
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_9c.hex_7f.Def_SparsificationLemma_Shrink
import Theorems.hex_5c.hex_65.Thm_SparsificationLemma_Shrink_card_light_le
import Theorems.hex_93.hex_63.Thm_SparsificationLemma_Shrink_card_heavy_le
import Theorems.hex_6e.hex_73.Thm_CountKSat_ProgC_stepC_some
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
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
import Theorems.hex_06.hex_a4.Thm_WidthK_Node_heavy
import Theorems.hex_73.hex_5a.Thm_WidthK_Node_light
import Theorems.hex_15.hex_59.Thm_WidthK_ProgMain_NF_singleton
import Theorems.hex_48.hex_f3.Thm_WidthK_ProgMain_nf_addP
import Theorems.hex_0a.hex_7d.Thm_WidthK_ProgMain_nf_length_eq
import Theorems.hex_0c.hex_9c.Thm_WidthK_ProgMain_toFin_addP
import Theorems.hex_78.hex_20.Thm_WidthK_ProgMain_toFin_singleton
import Theorems.hex_7e.hex_91.Thm_WidthK_Refine_stRefines
import Theorems.hex_cc.hex_4b.Thm_WidthK_stHeavyEq
import Theorems.hex_70.hex_38.Thm_WidthK_stLightEq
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
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog WidthK.ProgMain CountKSat
open SparsificationLemma.Shrink
variable {α : Type} [DecidableEq α] {θ : ℕ → ℕ} {F : Finset (Finset α)} {j : ℕ} {H : Finset α}
namespace SparsificationLemma.Shrink
theorem _root_.solution {k : ℕ} (hθ : ∀ i, 1 ≤ θ i) {x l h : CNode} (hx : NF x.1) (hred : Reduced (toFin x.1)) (hst : stepC θ k x = some (l, h)) :
    l.1.length ≤ x.1.length ∧ h.1.length ≤ x.1.length := by
  obtain ⟨H, P, hp, rfl, rfl⟩ := ProgC.stepC_some hst
  obtain ⟨j, hrule, hP, hnfP, hH⟩ := (Refine.stRefines θ k hθ).some x.1 H P hx hp
  have e1 : toFin (addP [H] x.1) = light (toFin x.1) H.toFinset := by
    rw [toFin_addP, toFin_singleton, stLightEq _ θ _ j _ hθ hred hrule.heart]
    simp
  have e2 : toFin (addP P x.1) = heavy (toFin x.1) j H.toFinset := by
    rw [toFin_addP, hP, stHeavyEq _ θ _ j _ hred hrule.heart]
  constructor
  · show (addP [H] x.1).length ≤ x.1.length
    rw [nf_length_eq (nf_addP (NF_singleton hH) hx), nf_length_eq hx, e1]
    exact card_light_le hθ hred hrule.heart
  · show (addP P x.1).length ≤ x.1.length
    rw [nf_length_eq (nf_addP hnfP hx), nf_length_eq hx, e2]
    exact card_heavy_le hred hrule.heart
end SparsificationLemma.Shrink
