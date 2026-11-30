-- Prove2me | solution 1 for AesGcmKdw256.casc1_step
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T19:46:41.763821+00:00
-- url     : https://prove2.me/submissions/101b7a7d-9adf-4860-a944-724f21e04529

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000
import Theorems.hex_b8.hex_9b.Thm_AesGcmFw_Reach_done
import Theorems.hex_ce.hex_cc.Thm_AesGcmKdw256_Casc1Seg_agree
import Theorems.hex_1b.hex_a8.Thm_AesGcmKdw256_Casc1Seg_out_flags
import Theorems.hex_3a.hex_17.Thm_AesGcmKdw256_Casc1Seg_out_mem
import Theorems.hex_a5.hex_bd.Thm_AesGcmKdw256_Casc1Seg_out_v1
import Theorems.hex_18.hex_df.Thm_AesGcmKdw256_Casc1Seg_out_v12
import Theorems.hex_fc.hex_e0.Thm_AesGcmKdw256_Casc1Seg_out_v16
import Theorems.hex_af.hex_50.Thm_AesGcmKdw256_Casc1Seg_out_v17
import Theorems.hex_82.hex_fb.Thm_AesGcmKdw256_Casc1Seg_out_v18
import Theorems.hex_fc.hex_c3.Thm_AesGcmKdw256_Casc1Seg_out_v19
import Theorems.hex_b2.hex_5b.Thm_AesGcmKdw256_Casc1Seg_out_v2
import Theorems.hex_9c.hex_a2.Thm_AesGcmKdw256_Casc1Seg_out_v20
import Theorems.hex_8d.hex_e1.Thm_AesGcmKdw256_Casc1Seg_out_v21
import Theorems.hex_b0.hex_ea.Thm_AesGcmKdw256_Casc1Seg_out_v22
import Theorems.hex_fb.hex_36.Thm_AesGcmKdw256_Casc1Seg_out_v23
import Theorems.hex_bf.hex_dc.Thm_AesGcmKdw256_Casc1Seg_out_v24
import Theorems.hex_ca.hex_19.Thm_AesGcmKdw256_Casc1Seg_out_v25
import Theorems.hex_4c.hex_95.Thm_AesGcmKdw256_Casc1Seg_out_v29
import Theorems.hex_f8.hex_fe.Thm_AesGcmKdw256_Casc1Seg_out_v3
import Theorems.hex_6c.hex_0a.Thm_AesGcmKdw256_Casc1Seg_out_v30
import Theorems.hex_51.hex_36.Thm_AesGcmKdw256_Casc1Seg_out_v31
import Theorems.hex_d5.hex_83.Thm_AesGcmKdw256_Casc1Seg_out_v4
import Theorems.hex_e1.hex_a8.Thm_AesGcmKdw256_Casc1Seg_out_v5
import Theorems.hex_9c.hex_97.Thm_AesGcmKdw256_Casc1Seg_out_v6
import Theorems.hex_a4.hex_0d.Thm_AesGcmKdw256_Casc1Seg_out_v7
import Theorems.hex_22.hex_23.Thm_AesGcmKdw256_Casc1Seg_out_v9
import Theorems.hex_d8.hex_d8.Thm_AesGcmKdw256_br_f5c
import Theorems.hex_f8.hex_e0.Thm_AesGcmKdw256_casc_cond
import Theorems.hex_34.hex_fe.Thm_AesGcmKdw256_casc_to_c
import Theorems.hex_17.hex_d3.Thm_AesGcmKdw256_casc_to_s
import Theorems.hex_35.hex_3e.Thm_AesGcmKdw256_goCasc1

section
-- module Solutions.AesGcmDebianKdec.K256.TRunC1
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem casc1_step_oai (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k : Nat} {s : State} (I : CIn pl ex g m0 k 1 s) :
    Reach (P pl ex) s (fun t => SIn pl ex g m0 k 2 k t ∨ CIn pl ex g m0 k 2 t) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have hkN := I.hk
  refine goCasc1 hP s _ I.run I.code I.pc I.al ?_ ?_
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, (runI iCasc1 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, decide (Casc1Seg.sym.x r = .reg r) = true := by decide +kernel
    intro r
    rw [(Casc1Seg.agree s).x, of_decide_eq_true (h r)]
    simp only [T.A.den]
  have hm := Casc1Seg.out_mem s
  have h9 := Casc1Seg.out_v9 s
  have h12 := Casc1Seg.out_v12 s
  have h16 := Casc1Seg.out_v16 s
  have h29 := Casc1Seg.out_v29 s
  have h1 := Casc1Seg.out_v1 s
  have h25 := Casc1Seg.out_v25 s
  have h23 := Casc1Seg.out_v23 s
  have h22 := Casc1Seg.out_v22 s
  have h20 := Casc1Seg.out_v20 s
  have h31 := Casc1Seg.out_v31 s
  have h30 := Casc1Seg.out_v30 s
  have h21 := Casc1Seg.out_v21 s
  have hs1 : (runI iCasc1 s).vregs.regs (BitVec.ofNat 5 2) = s.vregs.regs 1#5 := by
    show (runI iCasc1 s).vregs.regs 2#5 = _
    rw [Casc1Seg.out_v2, BitVec.or_self]
  have hsh : ∀ j, 1 + 2 ≤ j → j < 8 → (runI iCasc1 s).vregs.regs (BitVec.ofNat 5 j) =
      s.vregs.regs (BitVec.ofNat 5 (j - 1)) := by
    intro j hj1 hj2
    obtain rfl | rfl | rfl | rfl | rfl : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      omega
    · show (runI iCasc1 s).vregs.regs 3#5 = s.vregs.regs 2#5
      rw [Casc1Seg.out_v3, BitVec.or_self]
    · show (runI iCasc1 s).vregs.regs 4#5 = s.vregs.regs 3#5
      rw [Casc1Seg.out_v4, BitVec.or_self]
    · show (runI iCasc1 s).vregs.regs 5#5 = s.vregs.regs 4#5
      rw [Casc1Seg.out_v5, BitVec.or_self]
    · show (runI iCasc1 s).vregs.regs 6#5 = s.vregs.regs 5#5
      rw [Casc1Seg.out_v6, BitVec.or_self]
    · show (runI iCasc1 s).vregs.regs 7#5 = s.vregs.regs 6#5
      rw [Casc1Seg.out_v7, BitVec.or_self]
  have hz : (runI iCasc1 s).vregs.regs 17#5 = 0 ∧ (runI iCasc1 s).vregs.regs 18#5 = 0 ∧
      (runI iCasc1 s).vregs.regs 19#5 = 0 :=
    ⟨Casc1Seg.out_v17 s, Casc1Seg.out_v18 s, Casc1Seg.out_v19 s⟩
  have h24 : (runI iCasc1 s).vregs.regs 24#5 = if 1 + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3) := by
    rw [Casc1Seg.out_v24, I.t24, if_pos (by decide), if_pos (by decide)]
  refine br_f5c hP (runI iCasc1 s) _ hrun hCL hpc (s.regs.regs 5#5) _ (Casc1Seg.out_flags s) ?_
  have hcond := casc_cond I (by decide) 0x060#12 (by decide +kernel)
  generalize runI iCasc1 s = s' at hrun hCL hsp hal hx hm h9 h12 h16 h29 h1 h25 h23 h22 h20 h31 h30 h21 hs1 hsh hz h24 ⊢
  by_cases hN : g.N + 1 = k + 8
  · rw [if_pos (hcond.mpr hN)]
    exact Reach.done (Or.inl (casc_to_s (by decide) (by decide) I rfl hrun hCL hal hsp hN hx hm h9 h12
      h16 h29 (fun _ => hs1) hsh hz h23 h22 h20 (fun _ => h21) (fun h => absurd h (by decide)) h24
      h30 h31))
  · rw [if_neg (fun h => hN (hcond.mp h))]
    exact Reach.done (Or.inr (casc_to_c (by decide) I rfl hrun hCL hal hsp
      (by have := I.hr; omega) hx hm h9 h12 h16 h29 h1 hs1 hsh hz h25 h23 h22 h20 h21 h24 h30 h31))

end

end AesGcmKdw256
end

theorem solution : type_of% @AesGcmKdw256.casc1_step_oai := @AesGcmKdw256.casc1_step_oai
