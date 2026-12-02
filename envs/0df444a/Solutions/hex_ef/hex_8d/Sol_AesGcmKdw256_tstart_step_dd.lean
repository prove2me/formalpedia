-- Prove2me | solution 1 for AesGcmKdw256.tstart_step_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:38:04.805816+00:00
-- url     : https://prove2.me/submissions/1fa0f2b8-ff2d-4a70-a924-591b2a2d6c73

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000
import Theorems.hex_46.hex_4f.Thm_AesGcmAllFw_Reach_done_dd
import Theorems.hex_02.hex_8f.Thm_AesGcmAllFw_add_add_ofNat_dd
import Theorems.hex_19.hex_4a.Thm_AesGcmAllFw_canRead_slice_dd
import Theorems.hex_f6.hex_92.Thm_AesGcmKdw256_TStartSeg_agree_dd
import Theorems.hex_58.hex_fe.Thm_AesGcmKdw256_TStartSeg_out_flags_dd
import Theorems.hex_13.hex_f1.Thm_AesGcmKdw256_TStartSeg_out_mem_dd
import Theorems.hex_ec.hex_b0.Thm_AesGcmKdw256_TStartSeg_out_v12_dd
import Theorems.hex_e8.hex_dd.Thm_AesGcmKdw256_TStartSeg_out_v16_dd
import Theorems.hex_73.hex_04.Thm_AesGcmKdw256_TStartSeg_out_v1_dd
import Theorems.hex_04.hex_63.Thm_AesGcmKdw256_TStartSeg_out_v20_dd
import Theorems.hex_f2.hex_83.Thm_AesGcmKdw256_TStartSeg_out_v21_dd
import Theorems.hex_b6.hex_f5.Thm_AesGcmKdw256_TStartSeg_out_v22_dd
import Theorems.hex_13.hex_e5.Thm_AesGcmKdw256_TStartSeg_out_v23_dd
import Theorems.hex_77.hex_9c.Thm_AesGcmKdw256_TStartSeg_out_v24_dd
import Theorems.hex_15.hex_94.Thm_AesGcmKdw256_TStartSeg_out_v25_dd
import Theorems.hex_23.hex_65.Thm_AesGcmKdw256_TStartSeg_out_v29_dd
import Theorems.hex_b8.hex_5f.Thm_AesGcmKdw256_TStartSeg_out_v2_dd
import Theorems.hex_32.hex_3f.Thm_AesGcmKdw256_TStartSeg_out_v30_dd
import Theorems.hex_5d.hex_85.Thm_AesGcmKdw256_TStartSeg_out_v31_dd
import Theorems.hex_e1.hex_0a.Thm_AesGcmKdw256_TStartSeg_out_v3_dd
import Theorems.hex_05.hex_c8.Thm_AesGcmKdw256_TStartSeg_out_v4_dd
import Theorems.hex_d3.hex_d9.Thm_AesGcmKdw256_TStartSeg_out_v5_dd
import Theorems.hex_de.hex_f2.Thm_AesGcmKdw256_TStartSeg_out_v6_dd
import Theorems.hex_1d.hex_de.Thm_AesGcmKdw256_TStartSeg_out_v7_dd
import Theorems.hex_11.hex_8f.Thm_AesGcmKdw256_TStartSeg_out_v9_dd
import Theorems.hex_3a.hex_df.Thm_AesGcmKdw256_TStartSeg_out_x0_dd
import Theorems.hex_81.hex_e6.Thm_AesGcmKdw256_TStartSeg_out_x5_dd
import Theorems.hex_ce.hex_ef.Thm_AesGcmKdw256_br_f2c_dd
import Theorems.hex_bb.hex_f8.Thm_AesGcmKdw256_ext8_self_dd
import Theorems.hex_56.hex_18.Thm_AesGcmKdw256_goTStart_dd
import Theorems.hex_99.hex_f4.Thm_AesGcmKdw256_in_block_dd
import Theorems.hex_2e.hex_40.Thm_AesGcmKdw256_ks_of_tail_dd
import Theorems.hex_ee.hex_83.Thm_AesGcmKdw256_out_of_ks_dd
import Theorems.hex_3e.hex_67.Thm_AesGcmKdw256_sub_off_dd
import Theorems.hex_91.hex_aa.Thm_AesGcmKdw256_tab_read_dd
import Theorems.hex_43.hex_fd.Thm_AesGcmKdw256_toInt_rem_dd

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TRunTS
/-! # The tail of the dec-256 kernel: `TStart` (`+0xef8 … +0xf2c`) and its branch -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **`TStart`**: to stage 1 (eight blocks left) or to the cascade. -/
theorem tstart_step_dd_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k : Nat} {s : State}
    (I : TailIn pl ex g m0 k s) (hk1 : k < g.N) (hk2 : g.N ≤ k + 8)
    (hcpu : CpuHas kdBits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun t => SIn pl ex g m0 k 1 k t ∨ CIn pl ex g m0 k 1 t) := by
  have hbd := L.bound
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide)).trans E.r3
  have e4 : s.regs.regs 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N) :=
    (I.xother _ (by decide) (by decide)).trans E.r4
  have trs : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
      s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [e3]; exact tab_read_dd L I.mem (by omega) o h1 h2
  have nest : ∀ o : Nat, (s.regs.regs 3#5 + BitVec.ofNat 64 o) + 16#64 =
      s.regs.regs 3#5 + BitVec.ofNat 64 (o + 16) := by
    intro o; rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine goTStart_dd hP s _ I.run I.code I.pc I.al ?_ ?_ ?_
  · intro a len hl
    show s.mem.canRead (s.regs.regs 0#5 + _) len = true
    rw [I.x0, add_add_ofNat_dd]
    exact (I.mem.mono _ _).1 (canRead_slice_dd L.inR _ _ (by rw [L.xLen]; omega))
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 5#5 → (runI iTStart s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 5#5 → decide (TStartSeg.sym.x r = .reg r) = true := by
      decide +kernel
    intro r h0 h5
    rw [(TStartSeg.agree_dd s).x, of_decide_eq_true (h r h0 h5)]
    simp only [T.A.den]
  have h5 : s.regs.regs 4#5 - s.regs.regs 0#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
    rw [e4, I.x0, sub_off_dd _ _ _ (by omega)]; congr 1
    try omega
  refine br_f2c_dd hP (runI iTStart s) _ hrun hCL hpc _ _ (TStartSeg.out_flags_dd s) ?_
  -- facts on the state after the segment
  have v9 : leBytes 16 ((runI iTStart s).vregs.regs 9#5) = inB g k := by
    rw [TStartSeg.out_v9_dd, I.x0]; exact in_block_dd L I.mem k (Nat.le_refl _) hk1
  have v29 : (runI iTStart s).vregs.regs 29#5 = K14 g m0 := by
    rw [TStartSeg.out_v29_dd, BitVec.or_self]; exact I.v28
  have v12 : leBytes 16 ((runI iTStart s).vregs.regs 12#5) = outB g k := by
    rw [TStartSeg.out_v12_dd, BitVec.or_self, I.v28]
    have := ks_of_tail_dd I 0 (by decide) (by omega)
    rw [Nat.add_zero] at this
    exact out_of_ks_dd L this hk1 (by rw [← TStartSeg.out_v9_dd]; exact v9)
  have v16 : (runI iTStart s).vregs.regs 16#5 = swap64 (g.acc k) := by
    rw [TStartSeg.out_v16_dd, ext8_self_dd, I.v19]
  have hv : ∀ j, 1 ≤ j → j < 8 → (runI iTStart s).vregs.regs (BitVec.ofNat 5 j) =
      s.vregs.regs (BitVec.ofNat 5 j) := by
    intro j hj1 hj2
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · exact TStartSeg.out_v1_dd s
    · exact TStartSeg.out_v2_dd s
    · exact TStartSeg.out_v3_dd s
    · exact TStartSeg.out_v4_dd s
    · exact TStartSeg.out_v5_dd s
    · exact TStartSeg.out_v6_dd s
    · exact TStartSeg.out_v7_dd s
  have t8 : (runI iTStart s).vregs.regs 25#5 = ext8 (pw g.H 8) (pw g.H 8) := by
    rw [TStartSeg.out_v25_dd, show (0x00000000000000c0#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl,
      nest, trs _ (by decide) (by decide)]; exact congrArg₂ ext8 L.tab.p8 L.tab.p8
  have t78 : (runI iTStart s).vregs.regs 24#5 = kara (pw g.H 8) ++ kara (pw g.H 7) := by
    rw [TStartSeg.out_v24_dd, show (0x00000000000000c0#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl,
      trs _ (by decide) (by decide)]; exact L.tab.k78
  have t7 : (runI iTStart s).vregs.regs 23#5 = ext8 (pw g.H 7) (pw g.H 7) := by
    rw [TStartSeg.out_v23_dd, show (0x00000000000000a0#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl,
      nest, trs _ (by decide) (by decide)]; exact congrArg₂ ext8 L.tab.p7 L.tab.p7
  have t6 : (runI iTStart s).vregs.regs 22#5 = ext8 (pw g.H 6) (pw g.H 6) := by
    rw [TStartSeg.out_v22_dd, show (0x00000000000000a0#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl,
      trs _ (by decide) (by decide)]; exact congrArg₂ ext8 L.tab.p6 L.tab.p6
  have t56 : (runI iTStart s).vregs.regs 21#5 = kara (pw g.H 6) ++ kara (pw g.H 5) := by
    rw [TStartSeg.out_v21_dd, show (0x0000000000000080#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl,
      nest, trs _ (by decide) (by decide)]; exact L.tab.k56
  have t5 : (runI iTStart s).vregs.regs 20#5 = ext8 (pw g.H 5) (pw g.H 5) := by
    rw [TStartSeg.out_v20_dd, show (0x0000000000000080#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl,
      trs _ (by decide) (by decide)]; exact congrArg₂ ext8 L.tab.p5 L.tab.p5
  have x0 : (runI iTStart s).regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (k + 1)) := by
    rw [TStartSeg.out_x0_dd, I.x0, show (0x0000000000000010#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      add_add_ofNat_dd, show 16 * (k + 1) = 16 * k + 16 by omega]
  have x2 : (runI iTStart s).regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k) := by
    rw [hx _ (by decide) (by decide)]; exact I.x2
  have xo : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 →
      (runI iTStart s).regs.regs r = g.r0 r := fun r h0 h2 h5 => by
    rw [hx r h0 h5]; exact I.xother r h0 h2
  have mem : MemAt g m0 (runI iTStart s).mem k := by rw [TStartSeg.out_mem_dd]; exact I.mem
  have hcond : (((0x070#12).zeroExtend 64 : BitVec 64).toInt <
      (s.regs.regs 4#5 - s.regs.regs 0#5).toInt) ↔ g.N = k + 8 := by
    rw [h5, toInt_rem_dd _ (by omega), show ((0x070#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 (16 * 7)
      by decide +kernel, toInt_rem_dd _ (by omega)]
    omega
  have v30 := TStartSeg.out_v30_dd s
  have v31 := TStartSeg.out_v31_dd s
  have x5 := TStartSeg.out_x5_dd s
  generalize runI iTStart s = s' at hrun hCL hsp hal v9 v29 v12 v16 hv t8 t78 t7 t6 t56 t5 x0 x2 xo mem v30 v31 x5 ⊢
  by_cases h8 : g.N = k + 8
  · rw [if_pos (hcond.mpr h8)]
    refine Reach.done_dd (Or.inl ?_)
    exact
      { pc := rfl, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp
        hb := by omega, hkb := Nat.le_refl _, hk8 := hk2, x0 := x0, x2 := x2, xother := xo
        v9 := v9, v12 := v12, v16 := by rw [if_pos rfl]; exact v16, v29 := v29
        ks := fun j hj1 hj2 => by
          show KS g m0 (s'.vregs.regs (BitVec.ofNat 5 j)) _
          rw [hv j hj1 hj2, show k + 1 + (j - 1) = k + j by omega]
          exact ks_of_tail_dd I j hj2 (by omega)
        a17 := fun h => absurd h (by decide), a19 := fun h => absurd h (by decide)
        a18 := fun h => absurd h (by decide)
        tab := ⟨fun _ => t8, fun _ => t78, fun _ => t7, fun _ => t6, fun _ => t56, fun _ => t5,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        v30 := by
          show s'.vregs.regs 30#5 = _
          rw [v30, I.v30, h8]
        v31 := by
          show s'.vregs.regs 31#5 = _
          rw [v31, I.v31]
        mem := mem }
  · rw [if_neg (fun h => h8 (hcond.mp h))]
    refine Reach.done_dd (Or.inr ?_)
    exact
      { pc := rfl, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp
        hr := by omega, hk := hk1, x0 := x0, x2 := x2
        x5 := by
          show s'.regs.regs 5#5 = _
          rw [x5, h5]
        xother := xo, v9 := v9, v12 := v12, v16 := v16, v29 := v29
        ks1 := fun h => by
          show KS g m0 (s'.vregs.regs (BitVec.ofNat 5 1)) _
          rw [hv 1 (Nat.le_refl _) (by decide)]
          exact ks_of_tail_dd I 1 (by decide) h
        ks := fun j hj1 hj2 hjN => by
          show KS g m0 (s'.vregs.regs (BitVec.ofNat 5 j)) _
          rw [hv j hj1 hj2, show k + j + 1 - 1 = k + j by omega]
          exact ks_of_tail_dd I j hj2 (by omega)
        z := fun h => absurd h (by decide)
        t8 := t8, t7 := t7, t6 := t6, t5 := t5, t56 := t56
        t24 := by rw [if_pos (by decide)]; exact t78
        v30 := by
          show s'.vregs.regs 30#5 = _
          rw [v30, I.v30, show k + 9 - 1 = k + 8 by omega]
        v31 := by
          show s'.vregs.regs 31#5 = _
          rw [v31, I.v31]
        mem := mem }

end

end AesGcmKdw256
end

theorem solution : type_of% @AesGcmKdw256.tstart_step_dd_oai := @AesGcmKdw256.tstart_step_dd_oai
