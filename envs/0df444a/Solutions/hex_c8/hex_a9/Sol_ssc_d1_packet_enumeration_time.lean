-- Prove2me | solution 1 for ssc_d1_packet_enumeration_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:22.201098+00:00
-- url     : https://prove2.me/submissions/93b165ad-4934-49d6-af63-0a2fb4323f86

import Definitions.hex_c4.hex_69.Def_SscPacketWords
import Theorems.hex_af.hex_79.Thm_ssc_tm_counter_enumeration
import Mathlib.Data.Nat.Sqrt
import Theorems.hex_71.hex_3c.Thm_ssc_d1_packet_choice_width

theorem solution (C s r m : ℕ) (hs : 1≤s) (rowCap : r^1000≤s)
    (modeCap : m≤s*(C*s+64*(C*s)*s)) :
    let W := Ssc.D1.choiceBits r m
    ∃ t, Ssc.HaltsUsing Ssc.assignmentCounter (Ssc.counterInput W) (fun out=>out=[]) t (W+2) ∧
      (t:ℝ)≤(2:ℝ)^((260*(C:ℝ)+57)*(s:ℝ)^(9/10:ℝ)) := by
  let W := Ssc.D1.choiceBits r m
  have big : (1:ℝ)≤s := by exact_mod_cast hs
  have width := ssc_d1_packet_choice_width C s r m hs rowCap modeCap
  obtain ⟨_,t,cap,run⟩ := ssc_tm_counter_enumeration W
  have nonzero := Nat.one_le_two_pow (n:=W)
  have rough : t≤2^(4*W+5) := by
    calc
      t ≤ (3*W+5)*2^W := cap.trans (by nlinarith only [nonzero])
      _ ≤ 2^(3*W+5)*2^W := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = _ := by rw [←pow_add]; congr 1; omega
  refine ⟨t,run,?_⟩
  have roughR : (t:ℝ)≤(2:ℝ)^(4*W+5) := by exact_mod_cast rough
  apply roughR.trans
  rw [←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have atLeast := Real.one_le_rpow big (by norm_num : (0:ℝ)≤9/10)
  nlinarith only [width,atLeast]
