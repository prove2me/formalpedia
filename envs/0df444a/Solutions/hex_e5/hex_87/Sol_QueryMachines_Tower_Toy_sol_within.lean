-- Prove2me | solution 1 for QueryMachines.Tower.Toy.sol_within
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:18:46.75451+00:00
-- url     : https://prove2.me/submissions/c912a7c7-5bc6-41c2-80b9-5aaaf7c14ee1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_20.hex_55.Def_Tower_Toy_Defs
import Definitions.hex_4b.hex_41.Def_Tower_Toy_Spec
import Definitions.hex_fe.hex_27.Def_Tower_Kernel
import Definitions.hex_29.hex_05.Def_Tower_TowerRuns
import Definitions.hex_8a.hex_10.Def_StepMachines_Prog_SideBasics
import Mathlib.Tactic.Ring
import Definitions.hex_be.hex_fe.Def_Tower_Toy_Meets
import Theorems.hex_5a.hex_84.Thm_QueryMachines_Tower_Toy_size_start
import Theorems.hex_24.hex_08.Thm_QueryMachines_Tower_Toy_size_one
import Theorems.hex_98.hex_cb.Thm_QueryMachines_Tower_Toy_size_two
import Theorems.hex_d2.hex_c3.Thm_QueryMachines_Tower_Toy_size_done
import Theorems.hex_34.hex_30.Thm_QueryMachines_Tower_Toy_oracle_call
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_42.hex_5c.Thm_Groundwork_PolyT_elim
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
import Theorems.hex_bd.hex_86.Thm_QueryMachines_QueryMachine_close_subst
import Theorems.hex_d4.hex_51.Thm_QueryMachines_Tower_Toy_sumF_le
import Theorems.hex_27.hex_39.Thm_QueryMachines_Tower_wfHalt
import Theorems.hex_47.hex_bb.Thm_QueryMachines_Tower_wfMono
import Theorems.hex_3b.hex_1e.Thm_QueryMachines_Tower_wfQuery
import Theorems.hex_7c.hex_43.Thm_QueryMachines_Tower_wfStep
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
attribute [local simp] QueryMachines.QueryMachine.close_subst



set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Tower QueryMachines.Tower.Toy
open Groundwork Groundwork.Prog
namespace QueryMachines.Tower.Toy
theorem _root_.solution (ℓ0 M0 : ℕ) (c : ℕ × Bool) (f : List Bool → Option ℕ) (hG : (spec ℓ0 M0).Good c f) (tc tq : ℕ) :
    Sol.Within ((spec ℓ0 M0).oracle noG c f) (Sum.elim (fun _ => tc) (Sum.elim (fun _ => tq) noW)) c (TS c.1 tc tq) (SS ℓ0 M0) (sumF c.1 f) := by
  obtain ⟨l, b⟩ := c
  obtain ⟨hl, hf⟩ := hG
  replace hl : l ≤ ℓ0 := hl
  replace hf : ∀ q : List Bool, q.length = l → ∃ a, a ≤ M0 ∧ f q = some a := hf
  have hls := Nat.size_le_size hl
  have hV : sumF l f ≤ 2 ^ ℓ0 * M0 := (sumF_le M0 l f hf).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hl))
  have hVs := Nat.size_le_size hV
  show Sol.WithinFrom _ _ ((l, Sum.inl ()) : ℕ × Ph) (TS l tc tq) (SS ℓ0 M0) (sumF l f)
  cases l with
  | zero =>
    obtain ⟨a, ha, e⟩ := hf [] rfl
    have hval : sumF 0 f = a := by simp [sumF, e]
    rw [hval] at hVs ⊢
    have h2 : Sol.WithinFrom ((spec ℓ0 M0).oracle noG (0, b) f) (Sum.elim (fun _ => tc) (Sum.elim (fun _ => tq) noW)) ((0, Sum.inr (Sum.inr (Sum.inr a))) : ℕ × Ph) 0 (SS ℓ0 M0) a :=
      wfHalt rfl (by show size ((0, Sum.inr (Sum.inr (Sum.inr a))) : ℕ × Ph) ≤ _; rw [size_done, SS]; omega)
    have h1 := wfQuery (M := Sol) (s := ((0, Sum.inl ()) : ℕ × Ph)) (x := Sum.inr (Sum.inl [])) (v := a) rfl rfl e
      (by show size ((0, Sum.inl ()) : ℕ × Ph) ≤ _; rw [size_start, SS]; omega) h2
    exact wfMono h1 (by show 0 + tq ≤ tq; omega) le_rfl
  | succ l =>
    have hu : sumF l (fun q => f (false :: q)) ≤ sumF (l + 1) f := Nat.le_add_right _ _
    have hv : sumF l (fun q => f (true :: q)) ≤ sumF (l + 1) f := Nat.le_add_left _ _
    have hus := Nat.size_le_size hu
    have hvs := Nat.size_le_size hv
    generalize hU : sumF l (fun q => f (false :: q)) = u at *
    generalize hW : sumF l (fun q => f (true :: q)) = v at *
    have hsum : sumF (l + 1) f = u + v := by simp only [sumF, hU, hW]
    rw [hsum] at hVs hus hvs ⊢
    have h5 : Sol.WithinFrom ((spec ℓ0 M0).oracle noG (l + 1, b) f) (Sum.elim (fun _ => tc) (Sum.elim (fun _ => tq) noW)) ((l + 1, Sum.inr (Sum.inr (Sum.inr (u + v)))) : ℕ × Ph) 0 (SS ℓ0 M0) (u + v) :=
      wfHalt rfl (by show size ((l + 1, Sum.inr (Sum.inr (Sum.inr (u + v)))) : ℕ × Ph) ≤ _; rw [size_done, SS]; omega)
    have h4 := wfStep (M := Sol) (s := ((l + 1, Sum.inr (Sum.inr (Sum.inl (u, v)))) : ℕ × Ph)) rfl rfl
      (by show size ((l + 1, Sum.inr (Sum.inr (Sum.inl (u, v)))) : ℕ × Ph) ≤ _; rw [size_two, SS]; omega) h5
    have h3 := wfQuery (M := Sol) (s := ((l + 1, Sum.inr (Sum.inl u)) : ℕ × Ph)) (x := Sum.inl (l, true)) (v := v) rfl rfl (by rw [oracle_call, hW])
      (by show size ((l + 1, Sum.inr (Sum.inl u)) : ℕ × Ph) ≤ _; rw [size_one, SS]; omega) h4
    have h2 := wfQuery (M := Sol) (O := (spec ℓ0 M0).oracle noG (l + 1, b) f) (w := Sum.elim (fun _ => tc) (Sum.elim (fun _ => tq) noW)) (S := SS ℓ0 M0) (s := ((l + 1, Sum.inl ()) : ℕ × Ph))
      (x := Sum.inl (l, false)) (v := u) rfl (by simp [Sol, solAsk]) (by rw [oracle_call, hU])
      (by show size ((l + 1, Sum.inl ()) : ℕ × Ph) ≤ _; rw [size_start, SS]; omega)
      (by rw [show Sol.resume ((l + 1, Sum.inl ()) : ℕ × Ph) u = ((l + 1, Sum.inr (Sum.inl u)) : ℕ × Ph) by simp [Sol, solResume]]; exact h3)
    exact wfMono h2 (by show 0 + 1 + tc + tc ≤ 2 * tc + 1; omega) le_rfl
end QueryMachines.Tower.Toy
