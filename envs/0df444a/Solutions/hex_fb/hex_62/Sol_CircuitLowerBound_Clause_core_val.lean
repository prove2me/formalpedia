-- Prove2me | solution 1 for CircuitLowerBound.Clause.core_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:05:00.493387+00:00
-- url     : https://prove2.me/submissions/c087ef22-fcbb-478b-b43a-b9ca65159f38

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_54.hex_f4.Def_CircuitLowerBound_Circ_Blocks
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_c2.hex_c4.Def_ToTuring_Poly_Words
import Mathlib.Tactic
import Definitions.hex_81.hex_5b.Def_CircuitLowerBound_Circ_Clause
import Theorems.hex_94.hex_55.Thm_CircuitLowerBound_Clause_length_selG
import Theorems.hex_66.hex_ba.Thm_CircuitLowerBound_Clause_length_fldG
import Theorems.hex_f1.hex_5d.Thm_CircuitLowerBound_Clause_length_timeG
import Theorems.hex_e7.hex_fd.Thm_CircuitLowerBound_Clause_length_litG
import Theorems.hex_3b.hex_01.Thm_CircuitLowerBound_Clause_time_val
import Theorems.hex_56.hex_2a.Thm_CircuitLowerBound_Clause_pos_val
import Theorems.hex_98.hex_6a.Thm_CircuitLowerBound_Clause_sel_val
import Theorems.hex_4c.hex_8f.Thm_CircuitLowerBound_Clause_Fw_val
import Theorems.hex_29.hex_6f.Thm_CircuitLowerBound_Clause_wfa_gatesC
import Theorems.hex_c2.hex_f5.Thm_CircuitLowerBound_Clause_fbit_kind
import Theorems.hex_51.hex_bf.Thm_CircuitLowerBound_Clause_fbit_dq
import Theorems.hex_cb.hex_ef.Thm_CircuitLowerBound_Blocks_getD_toWord
import Theorems.hex_e8.hex_18.Thm_CircuitLowerBound_Blocks_gval_one
import Theorems.hex_47.hex_55.Thm_CircuitLowerBound_Blocks_gval_zero
import Theorems.hex_e1.hex_11.Thm_CircuitLowerBound_Blocks_num_congr
import Theorems.hex_54.hex_cc.Thm_CircuitLowerBound_Blocks_num_false
import Theorems.hex_8a.hex_18.Thm_CircuitLowerBound_Blocks_num_testBit
import Theorems.hex_68.hex_c0.Thm_CircuitLowerBound_Blocks_obeys_append
import Theorems.hex_9a.hex_a8.Thm_CircuitLowerBound_Blocks_obeys_flatMap
import Theorems.hex_61.hex_01.Thm_CircuitLowerBound_Blocks_obeys_wires
import Theorems.hex_28.hex_9f.Thm_CircuitLowerBound_Blocks_ofWord_append
import Theorems.hex_49.hex_4c.Thm_CircuitLowerBound_Blocks_wires_input
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_21.hex_44.Thm_Groundwork_PolyT_testBit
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
attribute [local fun_prop] Groundwork.PolyT.testBit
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
section
open CircuitLowerBound CircuitLowerBound.Clause
open ENP Groundwork CircuitLowerBound.Blocks
namespace CircuitLowerBound.Clause
theorem _root_.solution {n bq bt rb kbm Dq L P : ℕ} {tb : List TCl} (hn : n = rb + bt + bq) (hbt : 1 ≤ bt) (hR : tb.length < 2 ^ rb) (hL : bq + bt + 2 + kbm ≤ L)
    (hD : ∀ k ι i, Dq ≤ i → i < bq + 1 → (litI (tb.getD k zeroCl) ι).2.2.2.1.testBit i = false) {j : ℕ} (hj : j < 2 ^ n) {ι : ℕ} (hι : ι < 3)
    (v : ℕ → Bool) (hv : v = fun i => (wires (toWord n j) (toC (gatesC n bq bt rb kbm Dq P tb))).getD i false)
    (l : TLit) (hl : l = litI (tb.getD (j / 2 ^ (bt + bq)) zeroCl) ι) :
    ofWord (((outsL n bq bt rb tb.length kbm Dq L ι).take L).map v) =
      ((l.1 % 2 ^ kbm) * 2 ^ (bt + 1) + tval bt (j / 2 ^ bq % 2 ^ bt) l.2.1) * 2 ^ (bq + 1) + (qval P (j % 2 ^ bq) l.2.2.1 + l.2.2.2.1) % 2 ^ (bq + 1) ∧
    v ((outsL n bq bt rb tb.length kbm Dq L ι).getD L 0) = l.2.2.2.2 := by
  have hx : (toWord n j).length = n := length_toWord n j
  have hwf : WFa n (gatesC n bq bt rb kbm Dq P tb) := wfa_gatesC (by omega) (by omega) kbm Dq P tb
  have hob : Obeys v n (gatesC n bq bt rb kbm Dq P tb) := by
    have := obeys_wires (toWord n j) (gatesC n bq bt rb kbm Dq P tb) (by rw [hx]; exact hwf)
    rw [hx] at this
    rw [hv]
    exact this
  have hin : ∀ k < n, v k = j.testBit k := by
    intro k hk
    rw [hv]
    simp only
    rw [wires_input _ _ (by rw [hx]; exact hk), getD_toWord hk]
  rw [gatesC, obeys_append, obeys_append, obeys_append, obeys_flatMap v _ (k := szL bq bt) _ (length_litG n bq bt rb tb.length kbm Dq P) 3] at hob
  obtain ⟨⟨⟨hc, hsel⟩, hfld⟩, hlit⟩ := hob
  have e1 : n + ([(opZero, 0, 0), (opOne, 0, 0)] ++ selG n bq bt rb tb.length).length = n + 2 + rb * tb.length := by
    rw [List.length_append, length_selG]
    simp only [List.length_cons, List.length_nil]
    omega
  have e2 : n + ([(opZero, 0, 0), (opOne, 0, 0)] ++ selG n bq bt rb tb.length ++ fldG n rb kbm (5 + kbm + Dq) tb).length + szL bq bt * ι =
      offA n bq bt rb tb.length (5 + kbm + Dq) ι := by
    rw [List.length_append, List.length_append, length_selG, length_fldG, offA]
    simp only [List.length_cons, List.length_nil]
    omega
  rw [e1] at hfld
  have hlit' := hlit ι hι
  rw [e2, litG, obeys_append, length_timeG,
    show offA n bq bt rb tb.length (5 + kbm + Dq) ι + (3 * bt + 4) = offA n bq bt rb tb.length (5 + kbm + Dq) ι + 4 + 3 * bt by omega] at hlit'
  obtain ⟨htime, hpos⟩ := hlit'
  simp only [Obeys, gval_zero, gval_one, and_true] at hc
  obtain ⟨hZ, hO⟩ := hc
  -- the three parts of j
  have hrl : j / 2 ^ (bt + bq) < 2 ^ rb := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← Nat.add_assoc, ← hn]
    exact hj
  have hrb : ∀ i < rb, v (bq + bt + i) = (j / 2 ^ (bt + bq)).testBit i := by
    intro i hi
    rw [hin _ (by omega), Nat.testBit_div_two_pow, Nat.add_comm bq bt, Nat.add_comm i]
  have htb : ∀ i < bt, v (bq + i) = (j / 2 ^ bq % 2 ^ bt).testBit i := by
    intro i hi
    rw [hin _ (by omega), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i]
    simp [hi]
  have hqb : ∀ i < bq, v i = (j % 2 ^ bq).testBit i := by
    intro i hi
    rw [hin _ (by omega), Nat.testBit_mod_two_pow]
    simp [hi]
  have hE : ∀ k < tb.length, v (Ew n rb k) = decide (j / 2 ^ (bt + bq) = k) := fun k hk => sel_val hsel hO hrb hrl hk (hk.trans hR)
  have hF : ∀ f < 5 + kbm + Dq, v (Fw n rb tb.length (5 + kbm + Dq) ι f) = fbit kbm l f := fun f hf => by
    rw [hl]
    exact Fw_val hfld hZ hE hι hf
  have hT := time_val htime (md := l.2.1) (t := j / 2 ^ bq % 2 ^ bt) (by rw [hF 0 (by omega)]; rfl) (by rw [hF 1 (by omega)]; rfl) htb
    (Nat.mod_lt _ (by positivity))
  have hP := pos_val hpos (md := l.2.2.1) (q := j % 2 ^ bq) (dq := l.2.2.2.1) hZ (by rw [hF 2 (by omega)]; rfl) (by rw [hF 3 (by omega)]; rfl) hqb
    (Nat.mod_lt _ (by positivity)) (fun i hi => by
      unfold dWire
      split_ifs with h
      · rw [hF _ (by omega), fbit_dq]
      · rw [hZ, hl, hD _ _ i (by omega) hi])
  have hK : num (fun i => v (Fw n rb tb.length (5 + kbm + Dq) ι (5 + i))) kbm = l.1 % 2 ^ kbm := by
    rw [num_congr (c := l.1.testBit) fun i hi => by rw [hF _ (by omega), fbit_kind l hi], num_testBit]
  have hZs : num (fun _ => v n) (L - (bq + bt + 2 + kbm)) = 0 := by
    rw [hZ]
    exact num_false _
  unfold outsL
  constructor
  · rw [List.take_left' (by
      simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
      omega)]
    simp only [List.map_append, List.map_map, ofWord_append, List.length_append, List.length_map, List.length_range, List.map_cons, List.map_nil,
      List.length_cons, List.length_nil]
    change num (fun i => v (offA n bq bt rb tb.length (5 + kbm + Dq) ι + 4 + 3 * bt + 1 + 7 * i + 3)) (bq + 1) +
      2 ^ (bq + 1) * num (fun i => v (offA n bq bt rb tb.length (5 + kbm + Dq) ι + 3 + 3 * i + 1)) bt +
      2 ^ (bq + 1 + bt) * ofWord [v (offA n bq bt rb tb.length (5 + kbm + Dq) ι + 3 + 3 * bt)] +
      2 ^ (bq + 1 + bt + (0 + 1)) * num (fun i => v (Fw n rb tb.length (5 + kbm + Dq) ι (5 + i))) kbm +
      2 ^ (bq + 1 + bt + (0 + 1) + kbm) * num (fun _ => v n) (L - (bq + bt + 2 + kbm)) = _
    rw [hP, hK, hZs, ← hT]
    simp only [ofWord]
    ring
  · rw [List.getD_append_right _ _ _ _ (by
      simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
      omega)]
    have e : L - ((((List.range (bq + 1)).map fun i => offA n bq bt rb tb.length (5 + kbm + Dq) ι + 4 + 3 * bt + 1 + 7 * i + 3) ++
        ((List.range bt).map fun i => offA n bq bt rb tb.length (5 + kbm + Dq) ι + 3 + 3 * i + 1) ++ [offA n bq bt rb tb.length (5 + kbm + Dq) ι + 3 + 3 * bt] ++
        ((List.range kbm).map fun i => Fw n rb tb.length (5 + kbm + Dq) ι (5 + i)) ++ ((List.range (L - (bq + bt + 2 + kbm))).map fun _ => n)).length) = 0 := by
      simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
      omega
    rw [e, List.getD_cons_zero, hF 4 (by omega)]
    rfl
end CircuitLowerBound.Clause
