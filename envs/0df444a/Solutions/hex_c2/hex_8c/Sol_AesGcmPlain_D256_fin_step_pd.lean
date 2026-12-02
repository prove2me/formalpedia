-- Prove2me | solution 1 for AesGcmPlain.D256.fin_step_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:04:17.920769+00:00
-- url     : https://prove2.me/submissions/9b93cc29-86c0-48f5-8fe2-807f6944608d

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_cb.hex_7b.Def_PlnD000
import Theorems.hex_f5.hex_18.Thm_AesGcmAllFw_Reach_done_pd
import Theorems.hex_f4.hex_4a.Thm_AesGcmAllFw_add_add_ofNat_pd
import Theorems.hex_4a.hex_33.Thm_AesGcmAllFw_hi_append_pd
import Theorems.hex_d4.hex_4d.Thm_AesGcmAllFw_hi_lo_self_pd
import Theorems.hex_c7.hex_30.Thm_AesGcmAllFw_lo_append_pd
import Theorems.hex_23.hex_ae.Thm_AesGcmKdec_bytesOfBlock_blockOfBytes_pd
import Theorems.hex_50.hex_75.Thm_AesGcmPlain_D256_accLp_snoc_pd
import Theorems.hex_a0.hex_e1.Thm_AesGcmPlain_D256_accMp_snoc_pd
import Theorems.hex_bb.hex_33.Thm_AesGcmPlain_D256_fin_ghash_pd
import Theorems.hex_19.hex_23.Thm_AesGcmPlain_D256_fin_rest_pd
import Theorems.hex_9a.hex_aa.Thm_AesGcmPlain_D256_hi_top_pd
import Theorems.hex_f9.hex_4b.Thm_AesGcmPlain_D256_hl_ghash_pd
import Theorems.hex_21.hex_5f.Thm_AesGcmPlain_D256_mem_keptT_25_pd
import Theorems.hex_54.hex_bd.Thm_AesGcmPlain_D256_notin_25_pd
import Theorems.hex_b5.hex_6c.Thm_AesGcmPlain_D256_rel_shlafc_pd
import Theorems.hex_3c.hex_5c.Thm_AesGcmPlain_D256_sl_shlafc_pd
import Theorems.hex_ef.hex_89.Thm_AesGcmPlain_D256F1Seg_x_keep_pd
import Theorems.hex_30.hex_80.Thm_AesGcmPlain_blkOf_bytes_pd
import Theorems.hex_58.hex_c6.Thm_AesGcmPlain_end_mem_pd
import Theorems.hex_03.hex_80.Thm_AesGcmPlain_reachD256F1_pd
import Theorems.hex_00.hex_b9.Thm_AesGcmPlain_reachD256F2_pd
import Theorems.hex_15.hex_7a.Thm_AesGcmPlain_reach_shl_pd
import Theorems.hex_a5.hex_9d.Thm_AesGcmPlain_rev64_rev64_pd
import Theorems.hex_94.hex_4e.Thm_AesGcmPlain_wb_word_pd

section
-- module Solutions.AesGcmDebianAllPlainD.D256.Loop
/-! # The main loop of the dec-128 kernel (`+0x2c4 … +0x57c`, back branch `b.lt` at `+0x57c`)

`At pl ex g m0 off k s`: at text offset `off` (29828 = `+0x2c4`, or 30656 = `+0x580` after the loop), with `k`
input blocks loaded, `k - 2` output blocks written, the ciphertext blocks `k-4 … k-1` held for
hashing (`v4`, `v5` byte-reversed, `v6`, `v7` raw), blocks `k-2`, `k-1` decrypted up to the last
round key (`v2`, `v3`), the counter blocks of `k`, `k+1` in `v0`, `v1` and of `k+2`, `k+3` in
`x9`/`x12`, and `v11` the GHASH of the first `k - 4` blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem spAligned_of_sp' {s t : State} (h : t.sp = s.sp) : t.spAligned = s.spAligned := by
  unfold State.spAligned; rw [h]

theorem shlS_al (s : State) (pc : BitVec 64) : (shlS s pc).spAligned = s.spAligned := rfl

end

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.TailAcc
/-! # The GHASH accumulators of the dec-128 tail (`+0x814 … +0x8e8`)

The tail hashes its `r ≤ 4` blocks with the powers `H^r … H^1`; after some of them, with `m` still to
come, the three Karatsuba sums are `accLp H m cs`, `accHp H m cs`, `accMp H m cs` (as `accL` etc.,
each power raised by `m`). Each of `C3`, `C2`, `C1` adds one block, with the power `4`, `3`, `2`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem accLp_zero (H : BitVec 128) : ∀ cs, accLp H 0 cs = accL H cs
  | [] => rfl
  | c :: cs => by simp only [accLp, accL, tw, Nat.add_zero, accLp_zero H cs]
theorem accHp_zero (H : BitVec 128) : ∀ cs, accHp H 0 cs = accH H cs
  | [] => rfl
  | c :: cs => by simp only [accHp, accH, tw, Nat.add_zero, accHp_zero H cs]
theorem accMp_zero (H : BitVec 128) : ∀ cs, accMp H 0 cs = accM H cs
  | [] => rfl
  | c :: cs => by simp only [accMp, accM, tw, Nat.add_zero, accMp_zero H cs]

theorem accHp_snoc (H : BitVec 128) (m : Nat) (c : BitVec 128) : ∀ cs,
    accHp H m (cs ++ [c]) = accHp H (m + 1) cs ^^^ pm (hi c) (hi (tw H (m + 1)))
  | [] => by simp only [List.nil_append, accHp, List.length_nil, BitVec.xor_zero, BitVec.zero_xor,
      Nat.zero_add, Nat.add_comm 1 m]; exact BitVec.xor_comm _ _
  | d :: cs => by
    simp only [List.cons_append, accHp, List.length_append, List.length_cons, List.length_nil,
      accHp_snoc H m c cs, BitVec.xor_assoc]
    rw [show cs.length + (0 + 1) + 1 + m = cs.length + 1 + (m + 1) by omega]

theorem xorHead_snoc (Y b : BitVec 128) (bs : List (BitVec 128)) :
    xorHead Y (bs ++ [b]) = xorHead Y bs ++ [(if bs = [] then Y else 0) ^^^ b] := by
  cases bs with
  | nil => simp [xorHead]
  | cons d bs => simp [xorHead]

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.Tail
/-! # The tail of the dec-128 kernel: invariant between its segments

`TC k m`: `m ∈ {1,…,4}` tail blocks still to be stored (the `k` blocks before the tail written
and hashed), at the segment hashing ciphertext block `N - m` (`C3`, `C2`, `C1` or `F1`, text
31444, 31508, 31580, 31656): that ciphertext block raw in `v5`, its plaintext pending in `x7:x6`
(stored by the segment), the AES states of the later blocks in `v(4 - m + i)`, `v8` the
accumulator for the first tail block (else `0`), the Karatsuba sums of the tail blocks before it
in `v9`, `v10`, `v11`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem hl_succ (g : LG) (k j : Nat) (hkj : k ≤ j) :
    hl g k (j + 1) = hl g k j ++ [(if j = k then g.acc false k else 0) ^^^ cb g j] := by
  unfold hl
  rw [show j + 1 - k = (j - k) + 1 by omega, List.range_succ, List.map_append, List.map_cons,
    List.map_nil, xorHead_snoc, show k + (j - k) = j by omega]
  congr 3
  by_cases h : j = k
  · subst h; simp
  · have h' : j - k ≠ 0 := by omega
    simp [h, h']

/-- An `stp` of two words is a 128-bit store. -/
theorem stp_128 (m : Memory) (a l h : BitVec 64) :
    (m.write64 a l).write64 (a + 8#64) h = m.write128 a (h ++ l) := by
  show _ = (m.write64 a (lo (h ++ l))).write64 (a + 8#64) (hi (h ++ l))
  rw [lo_append_pd, hi_append_pd]

end

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.TailFin
/-! # The last block of the dec-128 tail (`F1`, `shl`, `F2`) in closed form

With `x1 = 128 N` the masks are all ones: `F1` leaves `v5`, `x6`, `x7` as they are and the
merge words `x4`, `x5` (read from the output block) are zero, so `F2` stores the pending
plaintext `x7:x6`. `F2` writes the counter word, the output block and `Xi` in this order; the
first two commute (`w128_w32_comm`), giving the order of `end_mem`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

/-! ## Masks -/

theorem and_7f' (N : Nat) (h : 128 * N < 2 ^ 64) :
    BitVec.ofNat 64 (128 * N) &&& 0x000000000000007f#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x000000000000007f#64 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  simp

/-! ## Memory: the counter word and the output block commute -/

/-! ## `F1` and `F2` -/

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.TailRun
/-! # The tail of the dec-128 kernel (`+0x7b4 … +0x9ac`): from `TailIn k` to the epilogue

`T0` loads ciphertext block `k` and decrypts it into `x7:x6`; the `T` cascade (`b.gt` after
`cmp x5, #48/#32/#16`, `x5 = 16 (N - k)`) enters `C3`, `C2`, `C1` or `F1` with `N - k` blocks to go
(`TC k (N - k)`); each `C` stores the pending plaintext, hashes the ciphertext block in `v5` and
loads and decrypts the next; `F1`, `shl`, `F2` hash the last block, store its plaintext, the
counter word and `Xi`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-! ## The last block -/

theorem swap_swap' (Y : BitVec 128) : swap64 (swap64 Y) = Y := by
  simp only [swap64, lo_append_pd, hi_append_pd, hi_lo_self_pd]

theorem xi_bytes' (Y : BitVec 128) :
    leBytes 16 (AesGcmAllFw.rev64 (swap64 Y)) = bytesOfBlock Y := by
  have h := blkOf_bytes_pd (AesGcmAllFw.rev64 (swap64 Y))
  rw [blkOf, rev64_rev64_pd, swap_swap'] at h
  conv_rhs => rw [h]
  rw [bytesOfBlock_blockOfBytes_pd _ (by simp [leBytes])]

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **The last block**: `F1`, the `shl`, `F2`, up to the epilogue. -/
theorem fin_step_pd_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (E : REnvD g) (houtR : Rd m0 g.out (16 * g.N)) {s : State} {k : Nat}
    (T : TC pl ex g m0 k 1 s) (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (AtEnd pl ex g m0 31852 false g.r0) := by
  have hb := L.bound
  have hkN := T.kN
  have hkm := T.km
  have e1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N) := (T.xk 1 (by decide)).trans E.r1
  have e3 : s.regs.regs 3#5 = g.xiP := (T.xk 3 (by decide)).trans E.r3
  have e15 : s.regs.regs 15#5 = BitVec.ofNat 64 (16 * g.N) := (T.xk 15 (by decide)).trans E.r15
  have e16 : s.regs.regs 16#5 = g.ivP := (T.xk 16 (by decide)).trans E.r16
  have h1 : s.regs.regs 1#5 &&& 0x000000000000007f#64 = 0#64 := by
    rw [e1]; exact and_7f' _ (by omega)
  have e2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (g.N - 1)) := T.x2
  refine reachD256F1_pd hP s _ T.run T.code (by rw [T.pc]; rfl) T.al ?_
    fun hrun1 hpc1 hCL1 hsp1 hmono1 => ?_
  · simp only [baseVal]; intro a len hl; rw [e2, add_add_ofNat_pd]
    exact (T.mem.mono _ _).1 (houtR _ _ (by omega))
  refine reach_shl_pd hcpu hP sl_shlafc_pd (by decide) (by decide) rel_shlafc_pd hrun1 hCL1 hpc1 ?_
  have k2 : (runI iD256F1 s).regs.regs 2#5 = s.regs.regs 2#5 :=
    D256F1Seg.x_keep_pd _ 2#5 (by decide)
  have k3 : (runI iD256F1 s).regs.regs 3#5 = s.regs.regs 3#5 :=
    D256F1Seg.x_keep_pd _ 3#5 (by decide)
  have k16 : (runI iD256F1 s).regs.regs 16#5 = s.regs.regs 16#5 :=
    D256F1Seg.x_keep_pd _ 16#5 (by decide)
  have hW2 : Wr (shlS (runI iD256F1 s) (pl.base + BitVec.ofNat 64 (31788 + 4))).mem
      (baseVal (shlS (runI iD256F1 s) (pl.base + BitVec.ofNat 64 (31788 + 4))) (some 2#5)) 16 := by
    rw [shlS_mem, baseVal, shlS_regs, k2]
    intro a len hl
    rw [e2, add_add_ofNat_pd]
    exact (hmono1 _ _).2 ((T.mem.mono _ _).2 (L.outW _ _ (by omega)))
  have hW16 : Wr (shlS (runI iD256F1 s) (pl.base + BitVec.ofNat 64 (31788 + 4))).mem
      (baseVal (shlS (runI iD256F1 s) (pl.base + BitVec.ofNat 64 (31788 + 4))) (some 16#5)) 16 := by
    rw [shlS_mem, baseVal, shlS_regs, k16, e16]
    intro a len hl
    exact (hmono1 _ _).2 ((T.mem.mono _ _).2 (L.ivW _ _ hl))
  have hW3 : Wr (shlS (runI iD256F1 s) (pl.base + BitVec.ofNat 64 (31788 + 4))).mem
      (baseVal (shlS (runI iD256F1 s) (pl.base + BitVec.ofNat 64 (31788 + 4))) (some 3#5)) 16 := by
    rw [shlS_mem, baseVal, shlS_regs, k3, e3]
    intro a len hl
    exact (hmono1 _ _).2 ((T.mem.mono _ _).2 (L.xiW _ _ hl))
  refine reachD256F2_pd hP _ _ (by rw [shlS_status]; exact hrun1) (by rw [shlS_mem]; exact hCL1)
    (shlS_pc _ _) (by rw [shlS_al, spAligned_of_sp' hsp1]; exact T.al) hW2 hW16 hW3
    fun hrun2 hpc2 hCL2 hsp2 hmono2 => ?_
  obtain ⟨a9, a10, a11⟩ := T.acc (by decide)
  have hg := fin_ghash_pd g.H _ _ _ _ s (pl.base + BitVec.ofNat 64 (31788 + 4)) h1 T.h T.v8 a9 a10 a11
  have hr := fin_rest_pd s (pl.base + BitVec.ofNat 64 (31788 + 4)) h1
  simp only at hg hr
  generalize hu : runI iD256F2 (shlS (runI iD256F1 s) (pl.base + BitVec.ofNat 64 (31788 + 4))) = u at hrun2 hpc2 hCL2 hsp2 hmono2 hg hr ⊢
  obtain ⟨rm, r0, rsp, rk⟩ := hr
  -- the accumulator
  have hX : leBytes 16 (u.vregs.regs 11#5) = bytesOfBlock (g.acc false g.N) := by
    have hc : blkOf (s.vregs.regs 5#5) ^^^ (if g.N - 1 = k then g.acc false k else 0) =
        (if g.N - 1 = k then g.acc false k else 0) ^^^ cb g (g.N - 1) := by
      rw [BitVec.xor_comm, blkOf_bytes_pd, T.ct]; rfl
    have hl1 := hl_succ g k (g.N - 1) (by omega)
    rw [show g.N - 1 + 1 = g.N by omega] at hl1
    have hx := hl_ghash_pd L k hkN
    rw [hl1, ← accLp_zero, ← accHp_zero, ← accMp_zero, accLp_snoc_pd, accHp_snoc, accMp_snoc_pd] at hx
    simp only [Nat.zero_add] at hx
    rw [hg, xi_bytes', ← hx, hc]
  have hw : (revW (s.regs.regs 12#5)).truncate 32 = AesGcmKdec.bswap32
      (AesGcmKdec.bswap32 (g.c0.extractLsb' 96 32) + BitVec.ofNat 32 g.N) := by
    rw [T.x12, wb_word_pd, hi_top_pd]
  have hdisj : ∀ i, i < 16 → ∀ j, j < 4 → g.out + BitVec.ofNat 64 (16 * (g.N - 1)) +
      BitVec.ofNat 64 i ≠ g.ivP + 0x000000000000000c#64 + BitVec.ofNat 64 j := by
    intro i hi j hj e
    rw [show (0x000000000000000c#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, add_add_ofNat_pd,
      add_add_ofNat_pd] at e
    exact L.ivD (12 + j) (by omega) (16 * (g.N - 1) + i) (by omega) e.symm
  have hm' : u.mem = Memory.write128 (Memory.writeSized (Memory.write128 s.mem
      (g.out + BitVec.ofNat 64 (16 * (g.N - 1))) (s.regs.regs 7#5 ++ s.regs.regs 6#5)) .W32
      (g.ivP + 0x000000000000000c#64) (revW (s.regs.regs 12#5))) g.xiP (u.vregs.regs 11#5) := by
    rw [rm, stp_128, e2, e16, e3]
  obtain ⟨mf, mp, mw, mo, mx, mi⟩ := end_mem_pd L T.mem (by omega) false _ _ _ T.pt hw hX u.mem hm'
  refine Reach.done_pd
    { pc := hpc2, run := hrun2, code := hCL2
      al := by rw [spAligned_of_sp' hsp2, shlS_al, spAligned_of_sp' hsp1]; exact T.al
      sp := by rw [rsp]; exact T.sp
      x0 := by rw [r0, e15]
      hi := fun r hr => by
        rw [rk r (notin_25_pd hr _ (by decide))]
        have := T.xk r.toNat (mem_keptT_25_pd r hr)
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      frame := mf, perm := mp, wok := mw, out := mo, xi := mx, iv := mi }

end

end AesGcmPlain.D256
end

theorem solution : type_of% @AesGcmPlain.D256.fin_step_pd_oai := @AesGcmPlain.D256.fin_step_pd_oai
