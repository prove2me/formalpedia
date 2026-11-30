-- Prove2me | solution 1 for PaddedDescent.F.Eval.val_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:00:08.200868+00:00
-- url     : https://prove2.me/submissions/cf30bb5c-8505-4baa-980f-5bd24cf48325

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_42.hex_96.Def_PaddedDescent_F_LenList
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
import Definitions.hex_ee.hex_92.Def_PaddedDescent_F_Eval
import Theorems.hex_dc.hex_f6.Thm_PaddedDescent_F_Eval_le_lamG
import Theorems.hex_c9.hex_46.Thm_Groundwork_Colouring_beta_le
import Theorems.hex_42.hex_5c.Thm_Groundwork_PolyT_elim
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
import Theorems.hex_e5.hex_ef.Thm_Groundwork_Prog_NetE_Pc_le
import Theorems.hex_91.hex_e8.Thm_Groundwork_Prog_NetE_Uc_eq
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
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum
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
open PaddedDescent PaddedDescent.F PaddedDescent.F.Eval
open Groundwork Groundwork.Prog Groundwork.Prog.NetE
open PaddedDescent.F.Mark (Cl trunc Good nSat occ placeAt placeE layersE Asked MCtx markF markN adm nProf cls WfL)
namespace PaddedDescent.F.Eval
theorem _root_.solution (hR : StR) (hD : StD) {C : Type} (F : FNet C) (c : C) (pad : U) (sched : List Lvl) (K g Ub₀ P : ℕ) (hg : g = 3 * K ^ 8)
    (N : Network (Fin g) (List Bool) (List Bool)) (hK : 2 ≤ K) (chain : Chain K sched) (col : K ^ g ≤ pad.length)
    (st : 2 ^ (P * (2 * g / K)) ≤ pad.length) (lab : 2 ^ P ≤ pad.length) (tab : 2 ^ ((K - 1) * lamG K g Ub₀ P) ≤ pad.length)
    (fits : Fits pad.length K (lamG K g Ub₀ P) (P * (2 * g / K)) 1 sched) (hN : F.toP.Presents c N 0 0) (hS : N.Sized P 0)
    (hU : N.U ≤ Ub₀) : ((rebalF pad K g F c).elim 0 fun I => ((descend pad sched I).map (bruteF pad 256)).sum) = N.value := by
  have hK0 : 0 < K := by omega
  have hβ : betaC K g F.toP c ≤ lamG K g Ub₀ P := by
    have h1 := Colouring.beta_le K g (Uc g F.toP c) (Pc g F.toP c)
    exact le_lamG hK0 h1 (by rw [Uc_eq F.toP hN]; exact hU) (Pc_le F.toP hN hS)
  obtain ⟨J, hJ, hz, hlen, hWF⟩ := hR _ pad K g F c N P 0 hK hg.ge hN hS col st lab
    ((Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hβ)).trans tab)
  have hWF' : WF K (lamG K g Ub₀ P) (P * (2 * g / K)) J :=
    ⟨hWF.lam_pos, le_lamG hK0 hlen hU le_rfl, hWF.rows, hWF.row_len, by simpa using hWF.abs_le⟩
  rw [hJ]
  simp only [Option.elim]
  rw [hD pad sched K _ _ J chain fits hWF', hz]
end PaddedDescent.F.Eval
