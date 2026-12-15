-- Prove2me | solution 1 for ChachaPolyCt.ml2_allocMetaOk_v4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T17:23:15.838038+00:00
-- url     : https://prove2.me/submissions/4ab9129d-54e7-4034-8253-397776ab8ed2

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_20.hex_48.Thm_Arm64Ct_ctCallOut_of_treach
import Theorems.hex_dd.hex_31.Thm_Arm64Ct_ctTraceEquiv_append
import Theorems.hex_aa.hex_71.Thm_Arm64Ct_ctTraceEquiv_of_clean
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_fb.hex_88.Thm_Arm64Ct_treach_call
import Theorems.hex_8b.hex_63.Thm_Arm64Ct_treach_done
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_d2.hex_ec.Thm_ChachaPolyCt_memOk
import Theorems.hex_87.hex_c1.Thm_Q772_Wrote_isRw_q837l
import Theorems.hex_7b.hex_70.Thm_Q772_Wrote_mono_q837l
import Theorems.hex_27.hex_4b.Thm_Q772_Wrote_trans_q837l
import Theorems.hex_de.hex_6f.Thm_Q772_Wrote_w64_q837l
import Theorems.hex_ae.hex_24.Thm_Q772_code_write64_q837l
import Theorems.hex_e6.hex_23.Thm_Q772_isRw_congr_q837l
import Theorems.hex_44.hex_b0.Thm_Q772_read64_congr_q837l
import Theorems.hex_a2.hex_b7.Thm_Q772_rwN_write64_q837l
import Theorems.hex_14.hex_de.Thm_Q812AM3_AC_hal_q837l
import Theorems.hex_77.hex_e3.Thm_Q812AM3_AC_hlt_q837l
import Theorems.hex_21.hex_61.Thm_Q812AM3_AC_mb_q837l
import Theorems.hex_5e.hex_a3.Thm_Q812AM3_AC_os_q837l
import Theorems.hex_dd.hex_79.Thm_Q812AM3_AC_short_q837l
import Theorems.hex_2c.hex_3c.Thm_Q812AM3_AC_si_q837l
import Theorems.hex_02.hex_02.Thm_Q812AM3_AC_sp80_q837l
import Theorems.hex_98.hex_40.Thm_Q812AM3_AC_stk_q837l
import Theorems.hex_7a.hex_e0.Thm_Q812AM3_AC_w336Rw_q837l
import Theorems.hex_07.hex_3d.Thm_Q812AM3_AC_win336_q837l
import Theorems.hex_09.hex_e7.Thm_Q812AM3_alB_nat_q837l
import Theorems.hex_c9.hex_c5.Thm_Q812AM3_b1OkX_q837l
import Theorems.hex_70.hex_21.Thm_Q812AM3_b1Ok_q837l
import Theorems.hex_42.hex_e8.Thm_Q812AM3_b2OkX_q837l
import Theorems.hex_07.hex_2f.Thm_Q812AM3_canMap_none_q837l
import Theorems.hex_b4.hex_19.Thm_Q812AM3_ctxB_q837l
import Theorems.hex_6a.hex_73.Thm_Q812AM3_ctxF_q837l
import Theorems.hex_7d.hex_5b.Thm_Q812AM3_ctx_image_q837l
import Theorems.hex_7b.hex_c1.Thm_Q812AM3_ctx_rw_q837l
import Theorems.hex_9b.hex_6e.Thm_Q812AM3_ctx_word_q837l
import Theorems.hex_63.hex_1a.Thm_Q812AM3_fB_nat_q837l
import Theorems.hex_28.hex_17.Thm_Q812AM3_fM_rd_q837l
import Theorems.hex_0e.hex_d2.Thm_Q812AM3_fM_rwN_q837l
import Theorems.hex_f9.hex_26.Thm_Q812AM3_fM_wrote_q837l
import Theorems.hex_71.hex_f7.Thm_Q812AM3_fRX_hi_q837l
import Theorems.hex_91.hex_50.Thm_Q812AM3_fR_hi_q837l
import Theorems.hex_67.hex_15.Thm_Q812AM3_inR_cases_q837l
import Theorems.hex_43.hex_3f.Thm_Q812AM3_inRange_add_q837l
import Theorems.hex_b6.hex_7e.Thm_Q812AM3_isRw_of_lazy_q837l
import Theorems.hex_e2.hex_96.Thm_Q812AM3_keepF64i_q837l
import Theorems.hex_94.hex_17.Thm_Q812AM3_mTailX_q837l
import Theorems.hex_e0.hex_92.Thm_Q812AM3_mTail_q837l
import Theorems.hex_d2.hex_34.Thm_Q812AM3_mzM_out_q837l
import Theorems.hex_c9.hex_bb.Thm_Q812AM3_mz_cells_in_q837l
import Theorems.hex_90.hex_03.Thm_Q812AM3_np_inMetaArea_q837l
import Theorems.hex_11.hex_8e.Thm_Q812AM3_pRun_q837l
import Theorems.hex_6a.hex_59.Thm_Q812AM3_pg_bytes_q837l
import Theorems.hex_1a.hex_fb.Thm_Q812AM3_r398_img_q837l
import Theorems.hex_a1.hex_9e.Thm_Q812AM3_r398_set_q837l
import Theorems.hex_98.hex_04.Thm_Q812AM3_r398_toNat_q837l
import Theorems.hex_83.hex_da.Thm_Q812AM3_rM1_rd_q837l
import Theorems.hex_8b.hex_d4.Thm_Q812AM3_rM1_u64_q837l
import Theorems.hex_ba.hex_34.Thm_Q812AM3_rM1_wrote_q837l
import Theorems.hex_2c.hex_a0.Thm_Q812AM3_slowK_of_q837l
import Theorems.hex_ea.hex_5b.Thm_Q812AM3_slowMX_q837l
import Theorems.hex_4a.hex_16.Thm_Q812AM3_slowTail_q837l
import Theorems.hex_2d.hex_2c.Thm_Q812AM3_spnf_perm_q837l
import Theorems.hex_d6.hex_35.Thm_Q812AM3_spnf_rd_q837l
import Theorems.hex_7b.hex_fb.Thm_Q812AM3_spnf_vm_q837l
import Theorems.hex_35.hex_92.Thm_Q812AM3_sub_inR_q837l
import Theorems.hex_7f.hex_b0.Thm_Q812AM3_thr64_q837l
import Theorems.hex_7d.hex_18.Thm_Q812AM3_u64_rwN_q837l
import Theorems.hex_c2.hex_6f.Thm_Q812AM3_u64_w64_q837l
import Theorems.hex_66.hex_73.Thm_Q812AM3_uhi_q837l
import Theorems.hex_ee.hex_41.Thm_Q812AM3_unf_cells_out_q837l
import Theorems.hex_9c.hex_8e.Thm_Q812AM3_win50_set_q837l
import Theorems.hex_b0.hex_86.Thm_Q812CF4_sSt_q837l
import Theorems.hex_92.hex_e0.Thm_Q812Fr2_add_ofNat_add_q837l
import Theorems.hex_cb.hex_2f.Thm_Q812Fr2_len_leBytes32_q837l
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l
import Theorems.hex_12.hex_fa.Thm_Q812L2_SV_cast_q837l
import Theorems.hex_47.hex_91.Thm_Q812L2_allPerm_congr_q837l
import Theorems.hex_cd.hex_b8.Thm_Q812L2_stJ_q837l
import Theorems.hex_4e.hex_52.Thm_Q812L2_stR_q837l
import Theorems.hex_67.hex_a1.Thm_Q812L2_x_addi_q837l
import Theorems.hex_5a.hex_40.Thm_Q812L2_x_b_q837l

section
-- module Solutions.Q837L.Q772.Common
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

end Q772
end

section
-- module Solutions.Q837L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

theorem read32_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega))]

/-! ## `frame` and `bound` -/


theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Mem.perm Mem.write8
  by_cases h : x = a
  · subst h
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · simp only [if_neg h]

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

theorem isRw_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m x) :
    IsRw (m.write8 a v) x := by
  refine ⟨(perm_write8 m a x v).trans h.1, ?_⟩
  by_cases e : x = a
  · subst e
    unfold Mem.metaReadable Mem.write8
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · have h2 := h.2
    unfold Mem.metaReadable at h2 ⊢
    unfold Mem.write8
    simp only [if_neg e]
    exact h2

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem code_write8 {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : Code m) (ha : IsRw m a) :
    Code (m.write8 a v) := by
  intro i hi
  have hi' := h i hi
  have ne : 0x1001000#64 + BitVec.ofNat 64 i ≠ a := by
    intro e
    rw [e, ha.1] at hi'
    exact absurd hi'.1 (by decide)
  rw [perm_write8, read8_write8, if_neg ne]
  exact hi'

theorem rwN_write8 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 8)
    (h : RwN m x n) : RwN (m.write8 a v) x n := fun i hi => isRw_write8 _ _ _ _ (h i hi)

theorem allPerm_rw (m : Memory) (p : Option Perm → Bool) (hp : p (some Perm.rw) = true) :
    ∀ n (a : BitVec 64), RwN m a n → m.allPerm p a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.1, hp, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_rw (m : Memory) :
    ∀ n (a : BitVec 64), RwN m a n → m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_rw m _ (by decide) n a h, allMeta_rw m n a h]
  rfl

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



theorem rwN_write32 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 32)
    (h : RwN m x n) : RwN (m.write32 a v) x n := by
  unfold Mem.write32
  exact rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ h)))

theorem code_write32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Code m) (ha : RwN m a 4) :
    Code (m.write32 a v) := by
  unfold Mem.write32
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))

theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write64_off (m : Memory) (a x : BitVec 64) (v : BitVec 64) (h : Off x a 8) :
    (m.write64 a v).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 7) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 6) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 5) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 4) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem bytes64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h4 : i < 32
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h5 : i < 40
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h6 : i < 48
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h7 : i < 56
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  unfold Mem.read64 Mem.write64
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes64 v

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr_q837l (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

end Q772
end

section
-- module Solutions.Q837L.Q772.Exec
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-! ## Register-only and control-flow instructions -/

theorem exec_adrp (s : State) (d : BitVec 5) (off pcv v : BitVec 64) (hd : (d == 31#5) = false)
    (hpc : s.pc = pcv) (h : (pcv &&& 0xfffffffffffff000#64) + off = v) :
    execInstPure (.adr true (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hpc; subst h
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

/-! ## Loads and stores -/

theorem exec_ldr (s : State) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hd : (d == 31#5) = false) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (hr : s.mem.canRead ea sz.bytes = true)
    (hv : ldVal w (s.mem.readSized sz false ea) = v) :
    execInstPure (.ldr w sz false (.gpr d) addr) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hv
  simp only [execInstPure, execLdr, hal, hea, hr, Bool.not_true, Bool.false_eq_true, if_false]
  cases w <;> simp [ldVal, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem eff_ldr (s s' : State) (w : Width) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hr : s.mem.canRead ea sz.bytes = true) :
    instEffects s s' (.ldr w sz false rt addr) = [.memRead ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hr, Bool.not_true, Bool.false_eq_true, if_false]

end Q772
end

section
-- module Solutions.Q837L.Q772.Wrote
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw_q837l (hx i hi)

theorem vmMeta_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    obtain ⟨hp, hr⟩ := h
    unfold Mem.perm at hp
    unfold Mem.metaReadable at hr
    unfold Mem.vmMeta Mem.write8
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, b⟩ <;> rw [hc] at hp hr <;> simp at hp
    simp only [Option.some.injEq]
    have : w.lazyFree = false := by
      simp only [VmMeta.readable, Bool.not_eq_true'] at hr
      exact hr
    show { w with lazyFree := false } = w
    rw [← this]
  · exact vmMeta_write8_ne m a x v e

theorem Wrote.w8 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 8) (ha : A a)
    (h : IsRw m a) : Wrote A m (m.write8 a v) :=
  ⟨fun x => perm_write8 m a x v, fun x => vmMeta_write8 m a x v h, fun x hx => by
    rw [read8_write8, if_neg]
    intro e; exact hx (e ▸ ha)⟩

theorem Wrote.next {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {n i : Nat}
    (w : Wrote A m m') (ha : InSet A a n) (h : RwN m a n) (hi : i < n) (v : BitVec 8) :
    Wrote A m (m'.write8 (a + BitVec.ofNat 64 i) v) :=
  w.trans_q837l (Wrote.w8 v (ha i hi) (w.isRw_q837l (h i hi)))

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _


end Q772
end

section
-- module Solutions.Q837L.Q812.Frame2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem mul_succ_le {k i S : Nat} (h : k < i) : k * S + S ≤ i * S := by
  have := Nat.mul_le_mul_right S (show k + 1 ≤ i by omega)
  rw [Nat.succ_mul] at this; exact this

/-! ## Geometry of groups -/

theorem si_wf {st : MallocngState} (hsi : StateInv st) : ∀ g ∈ st.groups, GroupWf st g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_parent {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
    ∃ pg ∈ st.groups, pg.groupId = pid ∧
      ∃ (h : pidx < pg.slots.length) (preq off : Nat),
        pg.slots[pidx]'h = .nestedGroup g.groupId preq off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_metaAreas {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_freeMeta {st : MallocngState} (hsi : StateInv st) :
    ∀ m ∈ st.freeMetaRing, m ≠ 0#64 ∧ ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem sizeClassUnits_pos : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc := by decide

theorem gfacts {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) : GFacts g := by
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, _, h12, h13, _, _, _, h17, _, _, _, _, _, _, h24⟩ := hwf
  refine ⟨?_, h17, ?_, ?_, ?_, ?_⟩
  · unfold GroupDesc.stride groupStride
    rcases h9 with h9 | h9
    · simp only [h9, if_true]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have := hc.2; omega
      · have := sizeClassUnits_pos _ h9
        unfold sizeClassStride UNIT; omega
    · have := (h10 h9).2.1
      simp only [h9, MMAP_SC]; simp
      omega
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.1; omega
    · rename_i hp; exact (h13 (by omega)).2.1
  · intro hp; unfold fpLen; simp only [hp, if_true]; exact (h12 hp).2.2.2.1
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.2; unfold PURE_USER_VA_LIMIT at this; omega
    · rename_i hp; have := (h13 (by omega)).2.2; unfold PURE_USER_VA_LIMIT at this; omega
  · intro k hk o r hs
    have := h24 k hk
    revert this hs
    cases g.slots[k] with
    | free _ => intro hs _; simp [slotInt] at hs
    | userAlloc aid req off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1
    | nestedGroup cid preq off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1


theorem wf_slot {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) :
    ∀ (idx : Nat) (hidx : idx < g.slots.length),
    let bitSet := ((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)
    match g.slots[idx]'hidx with
    | .free _ => bitSet = true
    | .userAlloc aid req off =>
        bitSet = false ∧
        aid < st.nextAllocId ∧
        off ≤ 255 ∧
        16 * off + req + 4 ≤ g.stride ∧
        (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
        (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
    | .nestedGroup cgid preq off =>
        bitSet = false ∧
        g.sc < 48 ∧
        off ≤ 255 ∧
        16 * off + preq + 4 ≤ g.stride ∧
        ∃ cg ∈ st.groups,
          cg.groupId = cgid ∧
          cg.sc < g.sc ∧
          cg.mapPages = 0 ∧
          cg.parentSlot = some (g.groupId, idx) ∧
          cg.nestingDepth = g.nestingDepth + 1 ∧
          cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
          preq = cg.nestedBytes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h24⟩ := hwf
  exact h24

theorem isChild_of_slot {st : MallocngState} (hsi : StateInv st) {p : GroupDesc}
    (hp : p ∈ st.groups) {idx : Nat} (hidx : idx < p.slots.length) {cid preq off : Nat}
    (hs : p.slots[idx] = .nestedGroup cid preq off) : ∃ c, IsChild st p c ∧ c.groupId = cid := by
  have h := wf_slot (si_wf hsi p hp) idx hidx
  simp only [hs] at h
  obtain ⟨_, _, _, hb, cg, hcg, hid, _, hmp, _, hdep, haddr, hpreq⟩ := h
  subst hpreq; subst hid
  exact ⟨cg, ⟨hp, hcg, hmp, hdep, idx, hidx, off, hs, hb, haddr⟩, rfl⟩

theorem parent_of {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (h0 : g.mapPages = 0) : ∃ p, IsChild st p g := by
  have hwf := si_wf hsi g hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _⟩ := hwf
  cases hps : g.parentSlot with
  | none => have := h11.1 hps; omega
  | some ps =>
    obtain ⟨pid, pidx⟩ := ps
    obtain ⟨pg, hpg, _, hidx, preq, off, hs⟩ := si_parent hsi g hg pid pidx hps
    obtain ⟨c, hc, hcid⟩ := isChild_of_slot hsi hpg hidx hs
    have : c = g := nodup_map_inj (si_ids hsi) hc.2.1 hg hcid
    subst this; exact ⟨pg, hc⟩

theorem slotAddr_toNat {st : MallocngState} (hsi : StateInv st) {g : GroupDesc}
    (hg : g ∈ st.groups) {k : Nat} (hk : k < g.slots.length) (o : Nat) (ho : 16 * o + 4 ≤ g.stride) :
    (g.slotAddr k + BitVec.ofNat 64 (16 * o)).toNat = g.groupAddr.toNat + (16 + k * g.stride + 16 * o) := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp; have := F.bound
  unfold GroupDesc.slotAddr
  rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l]
  omega

theorem slotInt_fp {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k : Nat} (hk : k < g.slots.length) {o r : Nat} (hor : 16 * o + r + 4 ≤ g.stride)
    {a : BitVec 64} : InSlotInt g k o r a → InFp g a := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp
  unfold InSlotInt InFp InRange; omega

theorem child_geom {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c) :
    ∃ idx, ∃ hidx : idx < p.slots.length, ∃ off,
      p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
      16 * off + c.nestedBytes + 4 ≤ p.stride ∧
      ∀ a, InFp c a ↔ InSlotInt p idx off c.nestedBytes a := by
  obtain ⟨hp, _, hmp, _, idx, hidx, off, hs, hb, haddr⟩ := hc
  refine ⟨idx, hidx, off, hs, hb, fun a => ?_⟩
  have h1 := slotAddr_toNat hsi hp hidx off (by omega)
  rw [← haddr] at h1
  have : fpLen c = c.nestedBytes := by unfold fpLen; simp [hmp]
  unfold InFp InSlotInt InRange; rw [this, h1]

theorem fp_child {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c)
    {a : BitVec 64} (ha : InFp c a) : InFp p a := by
  obtain ⟨idx, hidx, off, _, hb, hiff⟩ := child_geom hsi hc
  exact slotInt_fp hsi hc.1 hidx hb ((hiff a).1 ha)

theorem fp_top_eq {g : GroupDesc} (hp : 0 < g.mapPages) {a : BitVec 64} :
    InFp g a ↔ InRange g.groupAddr (g.mapPages * 4096) a := by
  unfold InFp fpLen; simp [hp]

theorem fp_top {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth < n → InFp g a → InTopGroup st a := by
  intro n
  induction n with
  | zero => intro g _ h; omega
  | succ n ih =>
    intro g hg hlt ha
    by_cases h0 : g.mapPages = 0
    · obtain ⟨p, hp⟩ := parent_of hsi hg h0
      exact ih p hp.1 (by have := hp.2.2.2.1; omega) (fp_child hsi hp ha)
    · exact ⟨g, hg, by omega, (fp_top_eq (by omega)).1 ha⟩


/-! ## User blocks -/

theorem mem_userBlocks {st : MallocngState} {e : BitVec 64 × Nat} (he : e ∈ userBlocks st) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ e = (h.slotAddr j + BitVec.ofNat 64 (16 * off), req) := by
  unfold userBlocks at he
  rw [List.mem_flatMap] at he
  obtain ⟨h, hh, he⟩ := he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨sl, j⟩, hx, hfx⟩ := he
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hx
  obtain ⟨hj, hsl⟩ := hx
  cases sl with
  | free _ => simp at hfx
  | nestedGroup _ _ _ => simp at hfx
  | userAlloc aid req off =>
    simp only [Option.some.injEq] at hfx
    exact ⟨h, hh, j, hj, aid, req, off, hsl, hfx.symm⟩

theorem live_slot {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ 16 * off + req + 4 ≤ h.stride ∧
      InSlotInt h j off req a := by
  obtain ⟨e, he, hr⟩ := ha
  obtain ⟨h, hh, j, hj, aid, req, off, hs, rfl⟩ := mem_userBlocks ((List.Perm.mem_iff habs).1 he)
  have F := gfacts (si_wf hsi h hh)
  have hb := F.slot j hj off req (by rw [hs]; rfl)
  refine ⟨h, hh, j, hj, aid, req, off, hs, hb, ?_⟩
  have := slotAddr_toNat hsi hh hj off (by omega)
  unfold InRange at hr; unfold InSlotInt; simp only at hr; omega

theorem live_top {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) : InTopGroup st a := by
  obtain ⟨h, hh, j, hj, _, _, _, _, hb, hin⟩ := live_slot hsi habs ha
  exact fp_top hsi _ h hh (Nat.lt_succ_self _) (slotInt_fp hsi hh hj hb hin)

theorem meta_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {a : BitVec 64}
    (ha : InMetaArea st a) : ¬ InLive L a := by
  intro hl
  have ht := live_top hsi habs hl
  have h3 := hsep.2.2.1 a ht
  rcases hsep.2.2.2.2.2.1 a ha with h | h
  · exact h3.1 h
  · exact h3.2 h


/-! ## Memory transfer -/

theorem readLe_congr {m m' : Memory} :
    ∀ n (a : BitVec 64), (∀ j < n, m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) →
      readLe m' a n = readLe m a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold readLe
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    have e : ∀ j, a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := fun j => by bv_omega
    have hr : readLe m' (a + 1#64) n = readLe m (a + 1#64) n := by
      apply readLe_congr n (a + 1#64)
      intro j hj
      have := h (j + 1) (by omega)
      rw [e, this]
    rw [h0, hr]

theorem len_leBytes16 (v : BitVec 16) : (leBytes16 v).length = 2 := rfl

/-! ## Groups in memory -/

theorem sa_sub4 (g : GroupDesc) (idx : Nat) :
    g.slotAddr idx - 4#64 = g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off_sub4 (g : GroupDesc) (idx o : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 (16 * o) - 4#64 =
      g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride + 16 * o) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off (g : GroupDesc) (idx x : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 x = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + x) := by
  unfold GroupDesc.slotAddr; rw [add_ofNat_add_q837l]

theorem se_sub5 (g : GroupDesc) (idx : Nat) :
    g.slotEndAddr idx - 5#64 = g.groupAddr + BitVec.ofNat 64 (7 + idx * g.stride + g.stride) := by
  unfold GroupDesc.slotEndAddr; rw [Nat.succ_mul]; bv_omega


/-! ## The context and `meta` areas -/

theorem inMeta_of {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 4096) :
    InMetaArea st (ma.base + BitVec.ofNat 64 y) := by
  refine ⟨ma, hma, ?_⟩
  have := (si_metaAreas hsi ma hma).2.2.2.1
  unfold PURE_USER_VA_LIMIT at this
  unfold InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InImage, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at *
  bv_omega

theorem libc_image {a : BitVec 64} (h : InRange libcAddr 0x68 a) : InImage a := by
  simp only [InImage, InRange, libcAddr] at *
  bv_omega

theorem libc_in (j : Nat) (x : Nat) (h : x + j < 0x68) :
    InRange libcAddr 0x68 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := by
  simp only [InRange, libcAddr]; bv_omega

end Q812Fr2
end

section
-- module Solutions.Q837L.Q812.Wrap2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 level 1: `malloc`, `free` and `realloc(NULL, n)` as tail calls

`malloc` and `free` are one `b` to `__libc_malloc_impl` / `__libc_free`; `realloc(NULL, n)` runs
ten instructions of `__libc_realloc` (saving and restoring `x29 x30 x21 x22` on the stack) and
branches to `__libc_malloc_impl` with `x0 = n`. Each contract follows from the callee's contract
(`minv_mallocImplOk_v2`, `minv_libcFreeOk_v2`) applied to the state at the tail branch's target.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812W2

/-! ## A tail call in lockstep -/

/-! ## Steps before the tail branch -/

/-! ## Return sites -/

/-! ## A state with only its program counter changed -/

/-! ## `malloc` -/

/-! ## `free` -/

/-! ## `realloc(NULL, n)`: the ten instructions before the tail branch -/

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem e_nil (u u' : State) (i : Instr) (hd : u.dit = true) (hcov : isDitCovered i = true)
    (hb : instEffectsBase u u' i = []) : instEffects u u' i = [] := by
  unfold instEffects; rw [hd, hcov]; exact hb

theorem x_stpPre (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)) u
      = { u with mem := ((u.mem.write64 (u.sp + off) (u.regs.read 29)).write64 (u.sp + off + 8#64)
          (u.regs.read 30)), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PreIndex .sp off) = (u.sp + off, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.writeReg64]
  rfl

theorem e_stpPre (u u' : State) (off : BitVec 64) (hd : u.dit = true) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off))
      = [.memWrite (u.sp + off) 8, .memWrite (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.PreIndex .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_stp (u : State) (r1 r2 : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false) :
    execInstPure (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)) u
      = { u with mem := ((u.mem.write64 (u.sp + off) (u.regs.read r1)).write64 (u.sp + off + 8#64)
          (u.regs.read r2)), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.readReg64, h1, h2]

theorem e_stp (u u' : State) (r1 r2 : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off))
      = [.memWrite (u.sp + off) 8, .memWrite (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_ldp (u : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) :
    execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)) u
      = { u with regs := ((u.regs.write d1 (u.mem.read64 (u.sp + off))).write d2
          (u.mem.read64 (u.sp + off + 8#64))), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1, h2]

theorem e_ldp (u u' : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off))
      = [.memRead (u.sp + off) 8, .memRead (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_ldpPost (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    execInstPure (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) u
      = { u with regs := ((u.regs.write 29 (u.mem.read64 u.sp)).write 30
          (u.mem.read64 (u.sp + 8#64))), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PostIndex .sp off) = (u.sp, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

theorem e_ldpPost (u u' : State) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off))
      = [.memRead u.sp 8, .memRead (u.sp + 8#64) 8] := by
  have e : (evalAddrMode u (.PostIndex .sp off)).1 = u.sp := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_movsp (u : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) u
      = { u with regs := u.regs.write 29 u.sp, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [addWC_add, BitVec.add_zero]

theorem x_movx (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm,
    shift64]

/-! ## The states of the prefix -/

theorem al16 (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 15#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem spAl (u : State) (h : u.sp.toNat % 16 = 0) : u.spAligned = true := by
  unfold CpuState.spAligned
  rw [show (0b1111#64 : BitVec 64) = 15#64 from rfl, al16 _ h]
  rfl

theorem wrote_w64' {A : BitVec 64 → Prop} {m m' : Memory} (w : Q772.Wrote A m m') (a v : BitVec 64)
    (ha : Q772.InSet A a 8) (h : Q772.RwN m a 8) : Q772.Wrote A m (m'.write64 a v) :=
  w.trans_q837l (Q772.Wrote.w64_q837l v ha (w.rwN h))

/-! ## What the stack writes keep -/

theorem img_got {a : BitVec 64} (h : InGot a) : InImage a := by
  unfold InGot at h; unfold InImage InRange
  have e1 : gotAddr.toNat = 0x100fe10 := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; unfold gotLen at h; omega

theorem img_vmlock {a : BitVec 64} (h : InVmlock a) : InImage a := by
  unfold InVmlock InRange at h; unfold InImage InRange
  have e1 : vmlockAddr.toNat = 0x1011e20 := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

theorem img_frozen {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  rcases h with h | h | h | ⟨h, -⟩
  · exact img_got h
  · unfold InRange at h; unfold InImage InRange
    have e1 : libcAddr.toNat = 0x1010f78 := rfl
    have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
    rw [e1] at h; rw [e2]; omega
  · exact img_vmlock h
  · unfold InThreadDesc InRange at h; unfold InImage InRange
    have e1 : threadDescAddr.toNat = 0x1011088 := rfl
    have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
    rw [e1] at h; rw [e2]; omega

theorem mr_of {m m' : Memory} {x : BitVec 64} (hp : m'.perm x = m.perm x)
    (hv : m'.vmMeta x = m.vmMeta x) (hx : m.metaReadable x = true) : m'.metaReadable x = true := by
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : m'.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at hx
  rw [hv]; exact hx

/-! ## `realloc(NULL, n)` -/

end Q812W2
end

section
-- module Solutions.Q837L.Q812.Calloc1
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: stepping tools

One instruction of `calloc` (`0x100b238`–`0x100b318`), of the `malloc` stub, or of the leaf
`__malloc_allzerop` (`0x100cbb4`–`0x100cd20`), the same in both runs, inside a `calloc` call
entered at `s` (whose return addresses lie below `0x100b238`).

`RV E u X v dom ps`: the state `u` of the leaf `__malloc_allzerop` entered at `E`: at `X`, with
the registers of `dom` holding `v`, the flags `ps` (when known), and memory, stack pointer and
the registers above `x18` as at `E`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

/-! ## One step inside `calloc` -/

/-! ## Register files -/

theorem rd_wr (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

/-! ## The leaf's states -/

end Q812C

namespace Q812C

/-! ## Flags of a subtraction -/

theorem fsub64_z (x y : BitVec 64) : (fsub64 x y).z = decide (x = y) := by
  unfold fsub64 AddWithCarry64
  simp only
  by_cases h : x = y
  · subst h; simp
    bv_omega
  · simp [h]
    bv_omega

theorem c_eq64 (x y : BitVec 64) : ConditionHolds .EQ (fsub64 x y) = decide (x = y) := by
  simp only [ConditionHolds, fsub64_z]

theorem c_ne64 (x y : BitVec 64) : ConditionHolds .NE (fsub64 x y) = decide (x ≠ y) := by
  simp only [ConditionHolds, fsub64_z]; simp

end Q812C
end

section
-- module Solutions.Q837L.Q812.Calloc2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: the leaf `__malloc_allzerop` (`0x100cbb4`–`0x100cd20`)

On a block `P` whose in-band header and group `meta` are as `mallocng` lays them out, the leaf
returns `1` exactly when the block's group is individually mapped (size class 63) or a trimmed
single-slot group, and `0` otherwise, reading only the header, the `meta`, the `meta_area` check
word, the secret and the size-class table.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem and_page (n : Nat) (hn : n < 2^64) : n &&& 18446744073709547520 = n / 4096 * 4096 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (18446744073709547520 : Nat) = (2^52 - 1) * 2^12 by rfl,
    show (4096 : Nat) = 2^12 by rfl, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : 12 ≤ i
  · simp only [h, decide_true, Bool.true_and, show i - 12 + 12 = i by omega]
    by_cases h2 : i - 12 < 52
    · simp [h2]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h2, this]
  · simp [h]
theorem toNat_page (F : BitVec 64) : (F &&& 0xfffffffffffff000#64).toNat = F.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]; exact and_page _ F.isLt

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).fst = x - y := by
  unfold AddWithCarry64; simp; bv_omega

end Q812C
end

section
-- module Solutions.Q837L.Q812.Calloc3
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: the inputs of `__malloc_allzerop` from the representation

For a user block `P` of a group `g` of the pure state `st` that `MRep` lays out in memory, the
bytes the leaf reads are the slot header, the group's `meta` pointer, the `meta` fields, the
`meta_area` check word and the context's secret (`AZ`), and the leaf returns `1` only for a group of
size class 63 or a trimmed single-slot group.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-! ## Little-endian words from bytes -/

theorem or8 (a x : Nat) : a * 2 ^ 8 ||| x % 2 ^ 8 = a * 2 ^ 8 + x % 2 ^ 8 := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]

theorem le32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem le64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem rwN_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (n : Nat) (hn : n ≤ bs.length) : Q772.RwN m a n := fun i hi => (h i (by omega)).1

theorem u64_read {m : Memory} {a v : BitVec 64} (h : U64At m a v) :
    m.read64 a = v ∧ m.canRead a 8 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 8 (Nat.le_refl _))⟩
  unfold Mem.read64
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 2 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 3 (by simp [leBytes64, leBytes32, leBytes16])).2,
    (h 4 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 5 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 6 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 7 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le64 v

theorem u32_read {m : Memory} {a : BitVec 64} {v : BitVec 32} (h : U32At m a v) :
    m.read32 a = v ∧ m.canRead a 4 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 4 (Nat.le_refl _))⟩
  unfold Mem.read32
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 2 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 3 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le32 v

/-! ## The flags word of a `meta` -/

/-! ## Read-only data: the size-class table -/

theorem canRead_of {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  have key : ∀ (n : Nat) (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    intro n
    induction n with
    | zero => intro a _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro a h
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      have ih' := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      obtain ⟨⟨p, hp, hr⟩, hm⟩ := h0
      refine ⟨?_, ?_⟩
      · unfold Mem.allPerm
        rw [hp, ih'.1]
        simp only [Bool.and_true]
        exact hr
      · unfold Mem.allMetaReadable
        rw [hm, ih'.2]
        rfl
  intro n a h
  unfold Mem.canRead
  rw [(key n a h).1, (key n a h).2]
  rfl

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q837L.Q812.ReallocFlags
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `__libc_realloc`: flag and instruction lemmas

Condition flags of `subs`/`cmp` (`AddWithCarry` with the second operand inverted and carry in
set) in terms of the operands' natural values, and closed forms of `execInstPure` for some of
the register-only instructions of `__libc_realloc` (0x100cd24–0x100d114). Building blocks for the
lockstep proof of `minv_reallocOk_v2`.
-/

open Arm64 ChachaPolyCt

namespace Q812Re

theorem awc64_c (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  rw [BitVec.msb_eq_decide]
  congr 1
  apply propext
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth]
  omega

theorem awc64_res (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth, BitVec.toNat_sub]
  omega

theorem awc64_z (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  have h := awc64_res x y
  simp only [AddWithCarry64, if_true] at h ⊢
  rw [h]
  by_cases e : x = y
  · subst e; simp
  · simp only [decide_eq_false e]
    rw [beq_eq_false_iff_ne]
    intro h0
    apply e
    have := congrArg BitVec.toNat h0
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    apply BitVec.eq_of_toNat_eq
    omega

theorem x_cmp64 (u : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) u
      = { u with pstate := (AddWithCarry64 (u.regs.read n) (~~~(u.regs.read m)) true).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm]


theorem toNat_eq_iff {w : Nat} (x y : BitVec w) : x = y ↔ x.toNat = y.toNat :=
  ⟨fun h => h ▸ rfl, BitVec.eq_of_toNat_eq⟩

/-- `cmp x, y; b.hi`: taken iff `y < x`. -/
theorem c_hi64 (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  have hc := awc64_c x y; have hz := awc64_z x y
  simp only [ConditionHolds, hc, hz, toNat_eq_iff]
  by_cases h : y.toNat < x.toNat
  · simp [h, Nat.le_of_lt h, Nat.ne_of_gt h]
  · simp [h]; omega

end Q812Re
end

section
-- module Solutions.Q837L.Q812.Extra3
/-!
# q812: generic facts about `MInv_v3` and `MExtra3`

Transfers between `MInv_v3`/`MInvZ_v3` and `MInv_v2`/`MInvZ_v2`, and preservation of `MExtra3`
under memory changes that keep permissions and VM metadata, and under pure-state changes that keep
every group's mapping (`groupAddr`, `mapPages`) and the `meta` bookkeeping.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X3

/-! ## Unpacking and packing -/

/-! ## `isAnon` is a function of `vmMeta` -/

theorem isAnon_eq (m : Memory) (a : BitVec 64) :
    m.isAnon a = match m.vmMeta a with
      | some v => v.anon
      | none => false := by
  unfold Mem.isAnon Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isAnon_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isAnon a = m.isAnon a := by
  rw [isAnon_eq, isAnon_eq, h]

/-! ## `MExtra3` under memory changes -/

/-! ## `MExtra3` under pure-state changes -/

end Q812X3
end

section
-- module Solutions.Q837L.Q812.Extra4
/-!
# q812: generic facts about `MInv_v4` and `AvailNotLazy`

Transfers between `MInv_v4`/`MInvZ_v4` and `MInv_v3`/`MInvZ_v3`, and preservation of `AvailNotLazy`
under memory changes that keep VM metadata (or only clear `lazyFree`), under `HeapFrame`, and under
pure-state changes that keep `availMetaAreas` and `availMetaAreaBrk`.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X4

/-! ## Unpacking and packing -/

/-! ## `isLazyFree` is a function of `vmMeta` -/

theorem isLazyFree_eq (m : Memory) (a : BitVec 64) :
    m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := by
  unfold Mem.isLazyFree Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isLazyFree_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  rw [isLazyFree_eq, isLazyFree_eq, h]

/-! ## `AvailNotLazy` under memory changes -/

/-- `AvailNotLazy` under a memory change that sets no byte lazily freed. -/
theorem availNotLazy_mono {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hm : ∀ a, s.mem.isLazyFree a = false → s'.mem.isLazyFree a = false) :
    AvailNotLazy s' st :=
  fun i hi => hm _ (hy i hi)

/-- `AvailNotLazy` under a memory change keeping `isLazyFree`. -/
theorem availNotLazy_mem {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hm : ∀ a, s'.mem.isLazyFree a = s.mem.isLazyFree a) : AvailNotLazy s' st :=
  availNotLazy_mono hy (fun a h => (hm a).trans h)

/-- `AvailNotLazy` under a memory change keeping VM metadata. -/
theorem availNotLazy_vm {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hv : ∀ a, s'.mem.vmMeta a = s.mem.vmMeta a) : AvailNotLazy s' st :=
  availNotLazy_mem hy (fun a => isLazyFree_congr (hv a))

/-- `AvailNotLazy` under a memory change keeping permissions and VM metadata. -/
theorem availNotLazy_pv {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a) :
    AvailNotLazy s' st :=
  availNotLazy_vm hy (fun a => (hpv a).2)

/-! ## `AvailNotLazy` under pure-state changes -/

/-- `AvailNotLazy` for a new pure state with the same uncarved `meta_area` pages. -/
theorem availNotLazy_pure {s : State} {st st' : MallocngState} (hy : AvailNotLazy s st)
    (haa : st'.availMetaAreas = st.availMetaAreas)
    (hab : st'.availMetaAreaBrk = st.availMetaAreaBrk) : AvailNotLazy s st' := by
  intro i hi
  rw [hab]; rw [haa] at hi; exact hy i hi

end Q812X4
end

section
-- module Solutions.Q837L.Q812.Svc
/-!
# q812: one lockstep `svc #0` step

`stSvc`: one `svc #0`, the same in both runs, under `kernelProgram k`: the next states are the
kernel's results `wrapSvcState (S b) (k (S b))`, the step's effects those of `linuxSvcEffects`.
`stSvcRet`: the register-only system calls (`brk`, `munmap`, `mremap`, `mmap`, `madvise`) when
both runs agree on the arguments, on the result `x0`, and the kernel returns normally.
`stPlace`: a placing call (`mmap`, `mremap`) under `KernelOk k` and the two runs' `PlacementView`.
`stMremap`: the `svc` of the `mremap` wrapper at `0x100d244`, with the kernel's normal return
derived from `execMremapRel` (pc + 4, only `x0`, memory and the budget changed).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Sv

open Q812C (TR)

/-! ## The `svc` instruction and its effects -/

theorem instEffects_svc (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  unfold instEffects
  split
  · rfl
  · rfl

theorem readReg64_gpr (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.read i := by
  unfold CpuState.readReg64
  simp [h]

theorem svcArgs_eq {s₁ s₂ s₁' s₂' : State} (nr : BitVec 64) (ha : ArgEq s₁ s₂)
    (hr : s₁'.regs.read 0 = s₂'.regs.read 0) : svcArgs s₁ s₁' nr = svcArgs s₂ s₂' nr := by
  unfold svcArgs
  rw [ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide),
    ha 5 (by decide), hr]

theorem clean_svcObs (nr : BitVec 64) (l : List (BitVec 64)) : Arm64Ct.Clean [.svcObs nr l] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  rfl

/-! ## The kernel's result -/

theorem wrap_cells (s r : State) (a : BitVec 64) :
    (wrapSvcState s r).mem.cells a = if (s.mem.perm a).frozen then s.mem.cells a else r.mem.cells a :=
  rfl

/-! ## One `svc #0` in both runs -/

/-! ## `mremap` -/

theorem status_setStatus (s : State) (e : ExecStatus) (h : (s.setStatus e).status = .Running) :
    e = .Running := h

theorem ite_or {c : Prop} [Decidable c] {a b : Prop} (h : if c then a else b) : a ∨ b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

theorem ite_eq_or {c : Prop} [Decidable c] {x a b : State} (h : x = if c then a else b) :
    x = a ∨ x = b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

/-! ## Normal returns -/

end Q812Sv
end

section
-- module Solutions.Q837L.Q812.Realloc3S
/-!
# q812 `realloc` over `MInv_v3`: tools for the `mremap` path

One instruction below the realloc frame (`cst2`, for the `mremap` wrapper, `__syscall_ret` and
`__errno_location`, whose pcs lie below `0x100b238`: these steps run with the stack pointer below
the call's entry stack pointer); the outcomes of a MAYMOVE `mremap` of a plain anonymous
read-write mapping (`mremap_out`); and the observables of `Mem.remapRw`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR)

/-! ## One step with the stack pointer below the entry's -/

theorem nns2 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hsp : u.sp.toNat < t.sp.toNat) (hm : ¬ InMain pcv) : ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [h1] at hsp; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction, the same in both runs, with the next states given, the stack pointer strictly
below the entry's. -/
theorem cst2 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i) (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain pcv := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) pcv o i eff (fun b _ => T b) hdec ha ho h4 hi hg hpc
    (fun b => nns2 (hg b).2.1 (hpc b) (hsp b) hpv) hx he hc h

/-! ## `mremap` -/


/-! ## `remapRw`'s observables -/

/-! ## Instructions of the wrapper, `__syscall_ret` and `__errno_location` -/


theorem x_bcT (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = true) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, h, CpuState.setPC]

theorem x_bcN (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = false) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, h, CpuState.advancePC]

theorem x_cmn4096 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 4096#64 false).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]


/-! ## Memory helpers -/


theorem code_wrap {S r : State} (h : Q772.Code S.mem) : Q772.Code (wrapSvcState S r).mem := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  have hf : (S.mem.perm (0x1001000#64 + BitVec.ofNat 64 i)).frozen = true := by rw [h1]; rfl
  have hc : (wrapSvcState S r).mem.cells (0x1001000#64 + BitVec.ofNat 64 i) =
      S.mem.cells (0x1001000#64 + BitVec.ofNat 64 i) := by
    rw [Q812Sv.wrap_cells, if_pos hf]
  refine ⟨?_, ?_⟩
  · unfold Mem.perm at h1 ⊢; rw [hc]; exact h1
  · unfold Mem.read8 at h2 ⊢; rw [hc]; exact h2


/-! ## More instruction forms -/

theorem x_stsp (u : State) (r : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hw : Q772.RwN u.mem (u.sp + off) 8) (hr : (r == 31#5) = false) :
    execInstPure (.str .X64 (.gpr r) (.Offset .sp off)) u
      = { u with mem := u.mem.write64 (u.sp + off) (u.regs.read r), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw, Bool.not_true,
    Bool.false_eq_true, if_false, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.readReg64, hr]

theorem e_stsp (u u' : State) (r : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true) (hw : Q772.RwN u.mem (u.sp + off) 8) :
    instEffects u u' (.str .X64 (.gpr r) (.Offset .sp off)) = [.memWrite (u.sp + off) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self, if_true]

end Q812R3S
end

section
-- module Solutions.Q837L.Q812.Realloc3W
/-!
# q812 `realloc` over `MInv_v3`: the `mremap` wrapper (`0x100d214`)

The wrapper `__mremap` (`__vm_wait` skipped: `MREMAP_FIXED` is not set), its `svc` (the kernel
`k`, `KernelOk`), `__syscall_ret` (`0x100b1fc`) with `__errno_location` (`0x100b0f0`) on an error
return, back to `0x100d104` in both runs: the run's registers `x19`–`x30` and stack pointer
restored, `x0` the result (`-1` after an error, the new base after a move), memory the kernel's
with the 0x90 stack bytes below the entry's stack pointer and, after an error, `errno` written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR rd_wr)

/-! ## `__syscall_ret`'s and the wrapper's epilogue (`0x100b214`–`0x100d254`) -/

/-! ## The wrapper's prologue (`0x100d214`–`0x100d240`) -/

theorem awc_add_c (x y : BitVec 64) : (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  simp only [AddWithCarry64, Bool.false_eq_true, if_false]
  rw [BitVec.msb_eq_decide]
  congr 1
  apply propext
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth]
  omega

theorem c_hi_cmnF (x : BitVec 64) (h : x.toNat + 4096 < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 x 4096#64 false).2 = false := by
  simp only [ConditionHolds, awc_add_c]
  simp; omega

/-! ## After the `svc`: `__syscall_ret` (`0x100d248`–`0x100b210`, then `0x100b214` or the
`errno` path) -/

theorem apartE (x a d : BitVec 64) (hd : x - a = d) (h1 : 8 ≤ d.toNat) (h2 : d.toNat + 8 ≤ 2 ^ 64) :
    Q772.Apart x 8 a 8 := by
  intro i hi
  unfold Q772.Off
  have : x + BitVec.ofNat 64 i - a = d + BitVec.ofNat 64 i := by rw [← hd]; bv_omega
  rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  omega

end Q812R3S
end

section
-- module Solutions.Q837L.Q812.L2Step
/-!
# q812 level 2: lockstep stepping inside the allocator's helper functions (Brief K, item 3)

`SV E u X SP m v ps O`: a run state `u` inside an internal call, at pc `X`, stack pointer `SP`,
memory `m`, every general register `j` holding `v j`, flags `ps` (when known), operating-system
state `O`, and the other fields as at the base state `E`. One step lemma per instruction shape
(`stR` register write, `stF` flags, `stJ` jump, `stStp`/`stStpPre`/`stStr` stores, `stLdp`/
`stLdpPost`/`stLdrSp`/`stLdr` loads, `stMrs`), each the same instruction in both runs, below the
entry stack pointer of the enclosing call (`TR k s`), so never a stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

theorem SV.good {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) :
    Q772.Code u.mem ∧ u.status = .Running ∧ u.dit = true :=
  ⟨by rw [h.mem]; exact h.code, h.status, h.dit⟩

theorem SV.weak {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) : SV E u X SP m v none O :=
  ⟨h.pc, h.sp, h.mem, h.regs, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp, h.fpsr,
    h.excl, h.os, h.code⟩

/-- The view of an entry state. -/
theorem sv_entry (u : State) (hc : Q772.Code u.mem) (hr : u.status = .Running)
    (hd : u.dit = true) : SV u u u.pc u.sp u.mem (fun j => u.regs.read j) none u.os :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ hp => (by cases hp), rfl, hr, hd, rfl, rfl, rfl, rfl, hc⟩

/-! ## The generic step -/

/-- One instruction, the same in both runs, below the enclosing call's entry stack pointer. -/
theorem gst {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Q812R3S.cst2 X o i eff T hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hlt b) hx he hc h ha ho h4 hpv hi

/-! ## Step shapes -/

/-- A compare: flags `p b`, next pc `Y`, no effects. -/
theorem stF {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (p : Bool → PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pstate := p b, pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (v b) (some (p b)) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, H.regs, fun q hq => (by cases hq; rfl), H.vregs, H.status, H.dit, H.tp,
    H.fpsr, H.excl, H.os, H.code⟩

/-- A store: new memory `m' b`, next pc `Y`, effects `eff`. -/
theorem stM {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (m' : Bool → Memory) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with mem := m' b, sp := SP', pc := Y })
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (hcode : ∀ b, Q772.Code (m' b))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m' b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, rfl, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    hcode b⟩

/-- A load or a pair load: registers `R b` (as the function `v'`), stack pointer `SP'`, next pc
`Y`, effects `eff`. -/
theorem stL {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (R : Bool → RegFile)
    (v' : Bool → BitVec 5 → BitVec 64) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := R b, sp := SP', pc := Y })
    (hR : ∀ b j, (R b).read j = v' b j)
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m b) (v' b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, H.mem, hR b, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    H.code⟩

/-! ## Instruction semantics -/

theorem x_nop (u : State) : execInstPure .nop u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.advancePC]

theorem x_adr (u : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr false (.gpr d) off) u
      = { u with regs := u.regs.write d (u.pc + off), pc := u.pc + 4#64 } := by
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, Bool.false_eq_true,
    if_false]

theorem x_adrp (u : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr true (.gpr d) off) u
      = { u with regs := u.regs.write d ((u.pc &&& 0xfffffffffffff000#64) + off), pc := u.pc + 4#64 } :=
  Q772.exec_adrp u d off u.pc _ hd rfl rfl

theorem x_bl (u : State) (off : BitVec 64) :
    execInstPure (.bl off) u = { u with regs := u.regs.write 30 (u.pc + 4#64), pc := u.pc + off } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.setPC]

theorem x_ret (u : State) :
    execInstPure (.ret (.gpr 30#5)) u = { u with pc := u.regs.read 30 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem x_movz (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d (imm.zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_movz32 (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d ((imm.zeroExtend 32).zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_subi (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (u.regs.read n - BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Q812C.awc_sub]

theorem x_addr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n + u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Q812W2.addWC_add]

theorem x_subr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n - u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Q812C.awc_sub]

theorem x_neg (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (-u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, Q812C.awc_sub]

theorem x_andr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .AND (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n &&& u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm,
    shift64]

theorem x_movw (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (((u.regs.read m).setWidth 32).setWidth 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm,
    shift32]

theorem x_sxtw (u : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .SBFM (.gpr d) (.gpr n) 0 31) u
      = { u with regs := u.regs.write d (sxtwV (u.regs.read n)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execBitfield, CpuState.readReg, CpuState.readReg64, hd, hn,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

/-! ## Stores and loads at the stack pointer -/

section mem

variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

theorem sv_spAl (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) (hal : SP.toNat % 16 = 0)
    (b : Bool) : (S b).spAligned = true := Q812W2.spAl _ (by rw [(hS b).sp]; exact hal)

theorem sv_rwN (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) {a : BitVec 64} {n : Nat}
    (h : ∀ b, Q772.RwN (m b) a n) (b : Bool) : Q772.RwN (S b).mem a n := by
  rw [(hS b).mem]; exact h b

/-- `stp x29, x30, [sp, #off]!` -/
theorem stStpPre (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off)
      (((m b).write64 (SP + off) (v b 29)).write64 (SP + off + 8#64) (v b 30)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have r1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine stM hS hlt o _ X' (SP + off) _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stpPre _ _ (hal' b) (r1 b) (r2 b), (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stpPre _ _ _ (hS b).dit (hal' b) (r1 b) (r2 b), (hS b).sp]
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

/-- `stp xr1, xr2, [sp, #off]` -/
theorem stStp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (r1 r2 : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP
      (((m b).write64 (SP + off) (v b r1)).write64 (SP + off + 8#64) (v b r2)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hr1 : (r1 == 31#5) = false := by decide) (hr2 : (r2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine stM hS hlt o _ X' SP _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stp _ _ _ _ (hal' b) (q1 b) (q2 b) hr1 hr2, (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stp _ _ _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

/-- `str xr, [sp, #off]` -/
theorem stStr (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (r : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.str .X64 (.gpr r) (.Offset .sp off)))
    (hw : ∀ b, Q772.RwN (m b) (SP + off) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP
      ((m b).write64 (SP + off) (v b r)) (v b) (ps b) (O b)) → TR k s T Q)
    (hr : (r == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw b
  refine stM hS hlt o _ X' SP _ [.memWrite (SP + off) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812R3S.x_stsp _ _ _ (hal' b) (q b) hr, (hS b).sp, (hS b).mem, (hS b).regs, (hS b).pc, hX']
  · rw [Q812R3S.e_stsp _ _ _ _ (hS b).dit (hal' b) (q b), (hS b).sp]
  · exact Q772.code_write64_q837l _ (hS b).code (hw b)

/-- `ldp xd1, xd2, [sp, #off]` -/
theorem stLdp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (d1 d2 : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP (m b)
      (upd (upd (v b) d1 ((m b).read64 (SP + off))) d2 ((m b).read64 (SP + off + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hd1 : (d1 == 31#5) = false := by decide) (hd2 : (d2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' SP
    (fun b => ((S b).regs.write d1 ((S b).mem.read64 (SP + off))).write d2 ((S b).mem.read64 (SP + off + 8#64)))
    _ [.memRead (SP + off) 8, .memRead (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldp _ _ _ _ (hal' b) (q1 b) (q2 b) hd1 hd2, (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write d1 _).write d2 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldp _ _ _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

/-- `ldp x29, x30, [sp], #off` -/
theorem stLdpPost (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) SP 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off) (m b)
      (upd (upd (v b) 29 ((m b).read64 SP)) 30 ((m b).read64 (SP + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem (S b).sp 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' (SP + off)
    (fun b => ((S b).regs.write 29 ((S b).mem.read64 SP)).write 30 ((S b).mem.read64 (SP + 8#64)))
    _ [.memRead SP 8, .memRead (SP + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldpPost _ _ (hal' b) (q1 b) (q2 b), (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write 29 _).write 30 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldpPost _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

/-- `ldr xd, [sp, #off]` -/
theorem stLdrSp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (d : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr .W64 .X64 false (.gpr d) (.Offset .sp off)))
    (hr : ∀ b, Q772.RwN (m b) (SP + off) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP (m b)
      (upd (v b) d ((m b).read64 (SP + off))) (ps b) (O b)) → TR k s T Q)
    (hd : (d == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr b
  have hea : ∀ b, evalAddrMode (S b) (.Offset .sp off) = (SP + off, none) := fun b => by
    simp only [evalAddrMode, CpuState.readReg64, (hS b).sp]
  have hca : ∀ b, checkAddrSPAligned (S b) (.Offset .sp off) = true := fun b => by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hal' b]
  refine stL hS hlt o _ X' SP (fun b => (S b).regs.write d ((S b).mem.read64 (SP + off)))
    (fun b => upd (v b) d ((m b).read64 (SP + off)))
    [.memRead (SP + off) 8] hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_)
    (Q772.clean_read _ _) h ha ho h4 hpv (fun e => by cases e)
  · rw [Q772.exec_ldr (S b) .W64 .X64 d _ (SP + off) ((S b).mem.read64 (SP + off)) hd (hca b) (hea b)
      (by rw [(hS b).mem]; exact Q772.canRead_rw (hr b)) rfl, (hS b).pc, hX', (hS b).sp]
  · show ((S b).regs.write d _).read j = _
    rw [rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · exact (hS b).regs j
  · rw [Q772.eff_ldr _ _ _ _ _ _ (SP + off) (hS b).dit (hca b) (by rw [hea b])
      (by rw [(hS b).mem]; exact Q772.canRead_rw (hr b))]

end mem

/-! ## Casting a view -/

/-! ## Stack windows -/

theorem win_set {B x : BitVec 64} {n o : Nat} (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n)
    (hn : n ≤ B.toNat) : Q772.InSet (Win B n) x 8 := by
  intro i hi
  unfold Win
  have : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := B.isLt
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]; omega
  omega

theorem win_rw {B x : BitVec 64} {n o : Nat} {m : Memory} (hW : ∀ a, Win B n a → IsRw m a)
    (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n) (hn : n ≤ B.toNat) : Q772.RwN m x 8 :=
  fun i hi => hW _ (win_set hx ho hn i hi)

theorem win_mono {B B' : BitVec 64} {n n' : Nat} (h1 : B.toNat ≤ B'.toNat)
    (h2 : B'.toNat - n' ≤ B.toNat - n) {a : BitVec 64} (h : Win B n a) : Win B' n' a := by
  unfold Win at *; omega

theorem toNat_addc (x : BitVec 64) (o : Nat) (h : x.toNat + o < 2 ^ 64) :
    (x + BitVec.ofNat 64 o).toNat = x.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]; exact Nat.mod_eq_of_lt h

theorem toNat_subc (x : BitVec 64) (n : Nat) (hn : n ≤ x.toNat) (hn' : 0 < n) (hn2 : n < 2 ^ 64) :
    (x + BitVec.ofNat 64 (2 ^ 64 - n)).toNat = x.toNat - n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ 64 - n < 2 ^ 64 by omega)]
  have := x.isLt
  omega

/-- Reads of a 3-slot frame `[A, A + 24)` after writing it. -/
theorem rd_frame3 (m : Memory) (A v0 v8 v16 : BitVec 64) (hA : A.toNat + 24 ≤ 2 ^ 64) :
    let M := ((m.write64 A v0).write64 (A + 8#64) v8).write64 (A + 16#64) v16
    M.read64 A = v0 ∧ M.read64 (A + 8#64) = v8 ∧ M.read64 (A + 16#64) = v16 := by
  intro M
  refine ⟨?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]

end Q812L2
end

section
-- module Solutions.Q837L.Q812.L2Sub
/-!
# q812 level 2: `__syscall_ret`, `__errno_location` and `__vm_wait` in both runs (Brief K, item 3)

- `sysretRun`: `__syscall_ret` (`0x100b1fc`) entered with a result `x0` below `-4096` (every
  system call the allocator makes returns normally): back at the return address with every
  register as at the entry, the 32 bytes below the entry stack pointer written.
- `errnoRun`: `__errno_location` (`0x100b0f0`): `x0 := errnoAddr`.
- `vmwaitRun`: `__vm_wait` (`0x100e948`) with `vmlock` zero (`EnvOk`): `x0`–`x3` set to
  `vmlockAddr`, `vmlockAddr + 4`, `0`, `1`, the 32 bytes below the entry stack pointer written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

theorem upd_apply (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) (j : BitVec 5) :
    upd v d x j = if j = d then x else v j := rfl

theorem upd_restore (v : BitVec 5 → BitVec 64) (a x y z w : BitVec 64) (hy : y = v 19)
    (hz : z = v 29) (hw : w = v 30) (j : BitVec 5) :
    upd (upd (upd (upd (upd v 29 a) 19 x) 19 y) 29 z) 30 w j = v j := by
  simp only [upd_apply]
  by_cases h30 : j = 30#5
  · subst h30; simp [hw]
  by_cases h29 : j = 29#5
  · subst h29; simp [hz]
  by_cases h19 : j = 19#5
  · subst h19; simp [hy]
  simp [h30, h29, h19]

theorem c_hi_cmn (x : BitVec 64) (h : x.toNat + 4096 < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 x 4096#64 false).2 = false := Q812R3S.c_hi_cmnF x h

theorem x_cmn4096 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 4096#64 false).2, pc := u.pc + 4#64 } :=
  Q812R3S.x_cmn4096 u

/-- `__syscall_ret` entered at `0x100b1fc` with stack pointer `SP`, return address `r` and a
result `x` with `x + 4096 < 2^64`: back at `r`, every register as at the entry, the 32 bytes below
`SP` written. -/
theorem sysretRun {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {r x : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100b1fc#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0) (h20 : 0x20 ≤ SP.toNat)
    (hW : ∀ b a, Win SP 0x20 a → IsRw (m b) a)
    (hr : ∀ b, v b 30 = r) (hx : ∀ b, v b 0#5 = x) (hx4 : x.toNat + 4096 < 2 ^ 64)
    (h : ∀ (T : Bool → State) (M : Bool → Memory), (∀ b, Q772.Wrote (Win SP 0x20) (m b) (M b)) →
      (∀ b, SV (E b) (T b) r SP (M b) (v b) none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have hAn : (SP + 0xffffffffffffffe0#64).toNat = SP.toNat - 0x20 :=
    toNat_subc SP 0x20 h20 (by decide) (by decide)
  have hA8 : (SP + 0xffffffffffffffe0#64 + 8#64).toNat = SP.toNat - 0x20 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hA16 : (SP + 0xffffffffffffffe0#64 + 16#64).toNat = SP.toNat - 0x20 + 16 := by
    rw [toNat_addc _ 16 (by omega), hAn]
  have hAl : (SP + 0xffffffffffffffe0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (SP + 0xffffffffffffffe0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have w0 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64) 8 := fun b =>
    win_rw (o := 0) (hW b) (by rw [hAn]; rfl) (by omega) h20
  have w8 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 8#64) 8 := fun b =>
    win_rw (o := 8) (hW b) hA8 (by omega) h20
  have w16 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 16#64) 8 := fun b =>
    win_rw (o := 16) (hW b) hA16 (by omega) h20
  -- stp x29, x30, [sp, #-0x20]!
  refine stStpPre hS hlt hal 0xa1fc 0xffffffffffffffe0#64 0x100b200#64 rfl w0 w8 (fun T1 h1 => ?_)
  -- cmn x0, #0x1000
  refine stF h1 hlA 0xa200 (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) 0x100b204#64 (fun _ => (AddWithCarry64 x 4096#64 false).2) rfl
    (fun b => by rw [x_cmn4096, (h1 b).regs, hx b, (h1 b).pc]; rfl) (fun T2 h2 => ?_)
  -- mov x29, sp
  refine stR_q837l h2 hlA 0xa204 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100b208#64 29 (fun b => (T2 b).sp) rfl
    (fun b => by rw [Q812W2.x_movsp]; rw [(h2 b).pc]; rfl) (fun T3 h3 => ?_)
    (hi := fun e => by cases e)
  -- str x19, [sp, #0x10]
  refine stStr h3 hlA hAl 0xa208 19 16#64 0x100b20c#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w16 b))) (fun T4 h4 => ?_)
  -- mov x19, x0
  refine stR_q837l h4 hlA 0xa20c (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) 0x100b210#64 19 (fun _ => x) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (h4 b).regs]; simp only [upd_apply]; rw [hx b, (h4 b).pc]; rfl)
    (fun T5 h5 => ?_)
  -- b.hi (not taken)
  refine stJ_q837l h5 hlA 0xa210 (.bCond .HI 16#64) 0x100b214#64 rfl
    (fun b => by rw [Q812R3S.x_bcN _ _ _ (by rw [(h5 b).fl _ rfl]; exact c_hi_cmn x hx4), (h5 b).pc]; rfl)
    (fun T6 h6 => ?_)
  -- the frame's memory
  have F := fun b => rd_frame3 (m b) (SP + 0xffffffffffffffe0#64) (v b 29) (v b 30) (v b 19)
    (by rw [hAn]; omega)
  -- ldr x19, [sp, #0x10]
  refine stLdrSp h6 hlA hAl 0xa214 19 16#64 0x100b218#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w16 b))))
    (fun T7 h7 => ?_)
  -- ldp x29, x30, [sp], #0x20
  refine stLdpPost h7 hlA hAl 0xa218 0x20#64 0x100b21c#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w0 b))))
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w8 b))))
    (fun T8 h8 => ?_)
  have hSP : SP + 0xffffffffffffffe0#64 + 0x20#64 = SP := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero SP
  have H8 := fun b => (h8 b).cast_q837l rfl hSP rfl (upd_restore (v b) _ _ _ _ _ (F b).2.2 (F b).1 (F b).2.1)
  -- ret
  refine stJ_q837l H8 hlt 0xa21c (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (H8 b).regs, hr b]) (fun T9 h9 => ?_)
  refine h T9 _ (fun b => ?_) (fun b => (h9 b).weak)
  have i0 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) h20
  have i8 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 8#64) 8 :=
    win_set (o := 8) hA8 (by omega) h20
  have i16 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 16#64) 8 :=
    win_set (o := 16) hA16 (by omega) h20
  exact Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (w0 b))
    _ _ i8 (w8 b)) _ _ i16 (w16 b)

/-! ## `__errno_location` -/

/-! ## `__vm_wait` (the short path: `vmlock` zero) -/

theorem vw_restore (v : BitVec 5 → BitVec 64) (sp y19 y20 y29 y30 : BitVec 64) (h19 : y19 = v 19)
    (h20 : y20 = v 20) (h29 : y29 = v 29) (h30 : y30 = v 30) (j : BitVec 5) :
    upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd v 29 sp) 19 vmlockAddr) 20
      0x1011e24#64) 2 0#64) 1 0x1011e24#64) 0 vmlockAddr) 3 1#64) 19 y19) 20 y20) 29 y29) 30 y30 j
      = vwRegs v j := by
  unfold vwRegs
  simp only [upd_apply]
  by_cases a30 : j = 30#5
  · subst a30; simp [h30]
  by_cases a29 : j = 29#5
  · subst a29; simp [h29]
  by_cases a20 : j = 20#5
  · subst a20; simp [h20]
  by_cases a19 : j = 19#5
  · subst a19; simp [h19]
  by_cases a3 : j = 3#5
  · subst a3; simp
  by_cases a0 : j = 0#5
  · subst a0; simp
  by_cases a1 : j = 1#5
  · subst a1; simp
  by_cases a2 : j = 2#5
  · subst a2; simp
  simp [a30, a29, a20, a19, a3, a0, a1, a2]

theorem rd_frame4 (m : Memory) (A v0 v8 v16 v24 : BitVec 64) :
    let M := (((m.write64 A v0).write64 (A + 8#64) v8).write64 (A + 16#64) v16).write64
      (A + 16#64 + 8#64) v24
    M.read64 A = v0 ∧ M.read64 (A + 8#64) = v8 ∧ M.read64 (A + 16#64) = v16 ∧
      M.read64 (A + 16#64 + 8#64) = v24 := by
  intro M
  refine ⟨?_, ?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]

theorem x_cbz32T (u : State) (t : BitVec 5) (off : BitVec 64) (h : u.regs.read t = 0#64)
    (ht : (t == 31#5) = false) :
    execInstPure (.cbz .W32 false (.gpr t) off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, ht, h,
    CpuState.setPC]

end Q812L2
end

section
-- module Solutions.Q837L.Q812.L2Kern
/-!
# q812 level 2: the kernel's allocator calls under `KernelOk` (Brief K, item 3)

- `k_brk`, `k_munmap`, `k_mprotect`: under `KernelOk k` the kernel's result at a `brk`, `munmap`,
  `mprotect` call is the deterministic function of upstream's table; `k_mmap`: at an `mmap` call
  it is a transition of `execMmapRel`.
- `KRet s s'`: `s'` is a normal return of a system call at `s` (only `x0`, memory and the OS
  state changed, pc + 4); `mmap_ret`, `munmap_ret`, `mprotect_ret`, `brk_ret`: every outcome of
  these calls in which the process keeps running is a `KRet`.
- `munmap_eq`, `mprotect_eq`, `brk_eq`: the cross-run equality of the returned `x0` and of the
  status of the non-placing calls, from the two runs' agreement on what the call reads (the
  `PlacementView`: arguments, perms, VM metadata, `physMemAvail`, status; for `brk` also `brk`
  and `brkStart`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-! ## The kernel's relation at each call -/

theorem k_brk {k : State → State} (hk : KernelOk k) (s : State) (h8 : s.regs.read 8 = 214#64) :
    k s = execBrk s := by
  have hs := hk.1 s
  unfold Syscall.standard Syscall.dispatch at hs
  rw [show s.readReg64 Reg.x8 = 214#64 from h8, show Syscall.standardTable.find? (·.1 == 214#64) =
    some (214#64, SvcRel.ofFn execBrk) from rfl] at hs
  exact hs

theorem k_mprotect {k : State → State} (hk : KernelOk k) (s : State) (h8 : s.regs.read 8 = 226#64) :
    k s = execMprotect s := by
  have hs := hk.1 s
  unfold Syscall.standard Syscall.dispatch at hs
  rw [show s.readReg64 Reg.x8 = 226#64 from h8, show Syscall.standardTable.find? (·.1 == 226#64) =
    some (226#64, SvcRel.ofFn execMprotect) from rfl] at hs
  exact hs

theorem k_mmap {k : State → State} (hk : KernelOk k) (s : State) (h8 : s.regs.read 8 = 222#64) :
    execMmapRel s (k s) := by
  have hs := hk.1 s
  unfold Syscall.standard Syscall.dispatch at hs
  rw [show s.readReg64 Reg.x8 = 222#64 from h8, show Syscall.standardTable.find? (·.1 == 222#64) =
    some (222#64, execMmapRel) from rfl] at hs
  exact hs

/-! ## Normal returns -/

theorem kret_x (s : State) (x : BitVec 64) : KRet s ((s.writeReg64 Reg.x0 x).advancePC) :=
  ⟨s.mem, s.os, x, rfl⟩

theorem kret_m (s : State) (m : Memory) (x : BitVec 64) :
    KRet s (((s.setMem m).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, s.os, x, rfl⟩

theorem kret_mp (s : State) (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s ((((s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, { s.os with physMemAvail := n }, x, rfl⟩

theorem kret_b (s : State) (b x : BitVec 64) :
    KRet s (((s.setBrk b).writeReg64 Reg.x0 x).advancePC) :=
  ⟨s.mem, { s.os with brk := b }, x, rfl⟩

theorem kret_bmp (s : State) (b : BitVec 64) (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s (((((s.setBrk b).setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, { s.os with brk := b, physMemAvail := n }, x, rfl⟩

theorem kret_ite (s : State) (c : Prop) [Decidable c] (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s (((if c then s.setMem m else (s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) := by
  by_cases hc : c
  · rw [if_pos hc]; exact kret_m _ _ _
  · rw [if_neg hc]; exact kret_mp _ _ _ _

theorem kret_svcRet {s r : State} (h : KRet s r) : Q812Sv.SvcRet s (wrapSvcState s r) := by
  obtain ⟨m, o, x, rfl⟩ := h
  refine ⟨rfl, rfl, fun i hi => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show (s.regs.write 0#5 x).read i = s.regs.read i
  rw [rd_wr, if_neg hi]

/-- Every outcome of `mmap` in which the process keeps running is a normal return. -/
theorem mmap_ret {s s' : State} (h : execMmapRel s s') (hr : s'.status = .Running) : KRet s s' := by
  unfold execMmapRel execMmapAt at h
  simp only at h
  repeat' (first
    | (refine Or.elim (Q812Sv.ite_or h) (fun h => ?_) (fun h => ?_))
    | (refine Or.elim (Q812Sv.ite_eq_or h) (fun h => ?_) (fun h => ?_))
    | (refine Or.elim h (fun h => ?_) (fun h => ?_))
    | (refine Exists.elim h (fun _ h => ?_))
    | (refine And.elim (fun _ h => ?_) h)
    | (subst h
       first
        | exact kret_x _ _
        | exact kret_m _ _ _
        | exact kret_mp _ _ _ _
        | exact kret_ite _ _ _ _ _
        | exact absurd (Q812Sv.status_setStatus _ _ hr) (by intro h; cases h)))

theorem kret_tac_mprotect {s s' : State} (h : s' = execMprotect s) (hr : s'.status = .Running) :
    KRet s s' := by
  unfold execMprotect at h
  simp only at h
  repeat' (first
    | (refine Or.elim (Q812Sv.ite_eq_or h) (fun h => ?_) (fun h => ?_))
    | (subst h
       first
        | exact kret_x _ _
        | exact kret_m _ _ _
        | exact kret_mp _ _ _ _
        | exact absurd (Q812Sv.status_setStatus _ _ hr) (by intro h; cases h)))

/-- `mprotect`'s outcomes in which the process keeps running are normal returns. -/
theorem mprotect_ret (s : State) (hr : (execMprotect s).status = .Running) :
    KRet s (execMprotect s) :=
  kret_tac_mprotect rfl hr

theorem kret_tac_brk {s s' : State} (h : s' = execBrk s) (hr : s'.status = .Running) :
    KRet s s' := by
  unfold execBrk at h
  simp only at h
  repeat' (first
    | (refine Or.elim (Q812Sv.ite_eq_or h) (fun h => ?_) (fun h => ?_))
    | (subst h
       first
        | exact kret_x _ _
        | exact kret_b _ _ _
        | exact kret_bmp _ _ _ _ _
        | exact absurd (Q812Sv.status_setStatus _ _ hr) (by intro h; cases h)))

/-- `brk`'s outcomes in which the process keeps running are normal returns. -/
theorem brk_ret (s : State) (hr : (execBrk s).status = .Running) : KRet s (execBrk s) :=
  kret_tac_brk rfl hr

/-! ## Cross-run equality of the non-placing calls -/

/-! ## One allocator `svc #0` in both runs, on the `SV` view -/

theorem eff_regOnly' (s s' : State) (nr : BitVec 64) (hnr : s.regs.read 8 = nr) (ho : RegOnly' nr)
    (hst : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs nr (Q812Sv.svcArgs s s' nr)] := by
  have r8 : s.readReg64 Reg.x8 = nr := by rw [← hnr]; rfl
  unfold linuxSvcEffects Q812Sv.svcArgs
  rw [r8, hst]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Q812L2
end

section
-- module Solutions.Q837L.Q812.L2Wrap
/-!
# q812 level 2: the `munmap` wrapper in both runs (Brief K, item 3)

`munmapRun`: musl's `munmap` (`0x100d2a4`: frame, `__vm_wait`, `svc #0` with `x8 = 215`,
`__syscall_ret`, epilogue) entered in both runs with the same registers, a call the kernel
accepts (page-aligned address, non-zero length inside the user VA space, no frozen byte, the
stack frames outside the range): back at the return address with `x0 = 0`, the kernel's `munmap`
applied to the memory at the `svc` (which differs from the entry memory only in the 64 bytes
below the entry stack pointer), and those 64 bytes written once more.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-! ## The kernel's successful `munmap` -/

theorem cells_read8 {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by
  unfold Mem.read8; rw [h]

theorem cells_isRw {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) (hr : IsRw m a) :
    IsRw m' a := by
  unfold IsRw Mem.perm Mem.metaReadable at *; rw [h]; exact hr

/-! ## `mprotect` -/

theorem ite_cells {c : Prop} [Decidable c] {a b : State} {x : BitVec 64} {y : Option (Option (Perm × LinuxVmMeta) × BitVec 8)}
    (h₁ : c → a.mem.cells x = y) (h₂ : ¬ c → b.mem.cells x = y) :
    (if c then a else b).mem.cells x = y := by
  by_cases hc : c
  · rw [if_pos hc]; exact h₁ hc
  · rw [if_neg hc]; exact h₂ hc

/-- Outside its range, `mprotect` keeps every cell. -/
theorem mprotect_cells_out (u : State) (a : BitVec 64)
    (ha : ¬ (a - untaggedAddr (u.regs.read 0#5)).toNat < pageAlignUp (u.regs.read 1#5).toNat) :
    (execMprotect u).mem.cells a = u.mem.cells a := by
  have r0 : u.readReg64 Reg.x0 = u.regs.read 0#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have r1 : u.readReg64 Reg.x1 = u.regs.read 1#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have hs : ∀ p, (u.mem.setPermNonFrozen (untaggedAddr (u.regs.read 0#5))
      (pageAlignUp (u.regs.read 1#5).toNat) p).cells a = u.mem.cells a := fun p => by
    show (if _ then _ else u.mem.cells a) = _
    rw [if_neg (by intro hc; rw [Bool.and_eq_true, Bool.and_eq_true] at hc; exact ha (of_decide_eq_true hc.1.1))]
  unfold execMprotect
  simp only [r0, r1]
  repeat' (first
    | (refine ite_cells (fun _ => ?_) (fun _ => ?_))
    | rfl
    | exact hs _)

end Q812L2
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_1
/-!
# q812 `__libc_free` (Brief M): stepping tools

`gst0`: one instruction at the entry stack pointer (before the prologue, and the final `ret`), not
a stop since its pc is not the return address. `stSvc2`, `svK2`, `vmwaitRun2`, `munmapRun2`: the
`L2Kern`/`L2Sub`/`L2Wrap` runs with the stack pointer strictly below the entry's in place of a
bound on the return address (free's caller `realloc` returns to `0x100cfb0`), and the `vmlock`
word off the stack window in place of a bound on the stack pointer.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


open Q812C (TR rd_wr upd)
open Q812L2

theorem nns0 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : pcv ≠ t.regs.read 30) (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ InMain pcv) :
    ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [hpc] at h1; exact hra h1
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction at a stack pointer at most the entry's, its pc not the return address. -/
theorem gst0 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) X o i eff (fun b _ => T b) hdec ha ho h4 hi (fun b => (hS b).good)
    (fun b => (hS b).pc)
    (fun b => nns0 (hS b).good.2.1 (hS b).pc (hra b) (by rw [(hS b).sp]; exact hle b) hpv) hx he hc h


theorem vmwaitRun2 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {r : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100e948#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0) (h20 : 0x20 ≤ SP.toNat)
    (hvm : ∀ i, i < 4 → ¬ Win SP 0x20 (vmlockAddr + BitVec.ofNat 64 i))
    (hW : ∀ b a, Win SP 0x20 a → IsRw (m b) a)
    (hlk : ∀ b, (m b).read32 vmlockAddr = 0#32) (hrw : ∀ b, Q772.RwN (m b) vmlockAddr 4)
    (hr : ∀ b, v b 30 = r)
    (h : ∀ (T : Bool → State) (M : Bool → Memory), (∀ b, Q772.Wrote (Win SP 0x20) (m b) (M b)) →
      (∀ b, SV (E b) (T b) r SP (M b) (vwRegs (v b)) (ps b) (O b)) → TR k s T Q) :
    TR k s S Q := by
  have hAn : (SP + 0xffffffffffffffe0#64).toNat = SP.toNat - 0x20 :=
    toNat_subc SP 0x20 h20 (by decide) (by decide)
  have hA8 : (SP + 0xffffffffffffffe0#64 + 8#64).toNat = SP.toNat - 0x20 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hA16 : (SP + 0xffffffffffffffe0#64 + 16#64).toNat = SP.toNat - 0x20 + 16 := by
    rw [toNat_addc _ 16 (by omega), hAn]
  have hA24 : (SP + 0xffffffffffffffe0#64 + 16#64 + 8#64).toNat = SP.toNat - 0x20 + 24 := by
    rw [toNat_addc _ 8 (by omega), hA16]
  have hAl : (SP + 0xffffffffffffffe0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (SP + 0xffffffffffffffe0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have w0 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64) 8 := fun b =>
    win_rw (o := 0) (hW b) (by rw [hAn]; rfl) (by omega) h20
  have w8 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 8#64) 8 := fun b =>
    win_rw (o := 8) (hW b) hA8 (by omega) h20
  have w16 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 16#64) 8 := fun b =>
    win_rw (o := 16) (hW b) hA16 (by omega) h20
  have w24 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 16#64 + 8#64) 8 := fun b =>
    win_rw (o := 24) (hW b) hA24 (by omega) h20
  have i0 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) h20
  have i8 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 8#64) 8 :=
    win_set (o := 8) hA8 (by omega) h20
  have i16 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 16#64) 8 :=
    win_set (o := 16) hA16 (by omega) h20
  have i24 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 16#64 + 8#64) 8 :=
    win_set (o := 24) hA24 (by omega) h20
  -- stp x29, x30, [sp, #-0x20]!
  refine stStpPre hS hlt hal 0xd948 0xffffffffffffffe0#64 0x100e94c#64 rfl w0 w8 (fun T1 h1 => ?_)
  -- mov x29, sp
  refine stR_q837l h1 hlA 0xd94c (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100e950#64 29
    (fun b => (T1 b).sp) rfl
    (fun b => by rw [Q812W2.x_movsp]; rw [(h1 b).pc]; rfl) (fun T2 h2 => ?_)
    (hi := fun e => by cases e)
  -- stp x19, x20, [sp, #0x10]
  refine stStp h2 hlA hAl 0xd950 19 20 16#64 0x100e954#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w16 b)))
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w24 b))) (fun T3 h3 => ?_)
  have W3 : ∀ b, Q772.Wrote (Win SP 0x20) (m b) ((((m b).write64 (SP + 0xffffffffffffffe0#64) (v b 29)).write64
      (SP + 0xffffffffffffffe0#64 + 8#64) (v b 30)).write64 (SP + 0xffffffffffffffe0#64 + 16#64)
      (v b 19) |>.write64 (SP + 0xffffffffffffffe0#64 + 16#64 + 8#64) (v b 20)) := fun b =>
    Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64'
      (Q772.Wrote.refl _ _) _ _ i0 (w0 b)) _ _ i8 (w8 b)) _ _ i16 (w16 b)) _ _ i24 (w24 b)
  -- nop
  refine stJ_q837l h3 hlA 0xd954 .nop 0x100e958#64 rfl
    (fun b => by rw [x_nop, (h3 b).pc]; rfl) (fun T4 h4 => ?_)
  -- adr x19, vmlock
  refine stR_q837l h4 hlA 0xd958 (.adr false (.gpr 19#5) 0x34c8#64) 0x100e95c#64 19 (fun _ => vmlockAddr) rfl
    (fun b => by
      rw [x_adr _ _ _ rfl, (h4 b).pc, show (0x100e958#64 : BitVec 64) + 0x34c8#64 = vmlockAddr by decide]
      rfl) (fun T5 h5 => ?_)
  -- add x20, x19, #4
  refine stR_q837l h5 hlA 0xd95c (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 19#5) 4#12 false) 0x100e960#64 20
    (fun _ => 0x1011e24#64) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, show (T5 b).regs.read 19#5 = vmlockAddr from (h5 b).regs 19#5,
        (h5 b).pc, show vmlockAddr + BitVec.setWidth 64 4#12 = 0x1011e24#64 by decide]
      rfl) (fun T6 h6 => ?_)
  -- ldr w2, [x19]
  have hal6 : ∀ b, checkAddrSPAligned (T6 b) (.Offset (.gpr 19#5) 0#64) = true := fun b => rfl
  have hea6 : ∀ b, evalAddrMode (T6 b) (.Offset (.gpr 19#5) 0#64) = (vmlockAddr, none) := fun b => by
    show ((T6 b).readReg64 (.gpr 19#5) + 0#64, none) = _
    rw [Q812Sv.readReg64_gpr _ _ (by decide), (h6 b).regs]
    rfl
  have hr6 : ∀ b, (T6 b).mem.canRead vmlockAddr MemWidth.W32.bytes = true := fun b => by
    rw [(h6 b).mem]; exact Q772.canRead_rw ((W3 b).rwN (hrw b))
  have hm32 : ∀ b, (T6 b).mem.read32 vmlockAddr = 0#32 := fun b => by
    rw [(h6 b).mem]
    exact (Q772.read32_congr (P := fun x => ¬ Win SP 0x20 x) (fun x hx => (W3 b).rd x hx) _
      hvm).trans (hlk b)
  have hv6 : ∀ b, Q772.ldVal .W32 ((T6 b).mem.readSized .W32 false vmlockAddr) = 0#64 := fun b => by
    unfold Q772.ldVal Mem.readSized
    dsimp only
    rw [hm32 b]
    rfl
  refine stL h6 hlA 0xd960 (.ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 19#5) 0#64)) 0x100e964#64
    (SP + 0xffffffffffffffe0#64) (fun b => (T6 b).regs.write 2 0#64)
    (fun b => upd (upd (upd (upd (v b) 29 (T1 b).sp) 19 vmlockAddr) 20 0x1011e24#64) 2 0#64)
    [.memRead vmlockAddr MemWidth.W32.bytes] rfl
    (fun b => by
      rw [Q772.exec_ldr (T6 b) .W32 .W32 2#5 _ vmlockAddr 0#64 rfl (hal6 b) (hea6 b) (hr6 b) (hv6 b),
        (h6 b).sp, (h6 b).pc]
      rfl)
    (fun b j => by
      show ((T6 b).regs.write 2 0#64).read j = _
      rw [rd_wr, (h6 b).regs]; rfl)
    (fun b => Q772.eff_ldr _ _ .W32 .W32 _ _ vmlockAddr (h6 b).dit (hal6 b) (by rw [hea6 b]) (hr6 b))
    (Q772.clean_read _ _) (fun T7 h7 => ?_)
  -- mov x1, x20
  refine stR_q837l h7 hlA 0xd964 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0) 0x100e968#64 1
    (fun _ => 0x1011e24#64) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (h7 b).regs, (h7 b).pc]; rfl) (fun T8 h8 => ?_)
  -- mov x0, x19
  refine stR_q837l h8 hlA 0xd968 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) 0x100e96c#64 0
    (fun _ => vmlockAddr) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (h8 b).regs, (h8 b).pc]; rfl) (fun T9 h9 => ?_)
  -- mov w3, #1
  refine stR_q837l h9 hlA 0xd96c (.moveWide .W32 .MOVZ (.gpr 3#5) 1#16 0) 0x100e970#64 3
    (fun _ => 1#64) rfl
    (fun b => by rw [x_movz32 _ _ _ rfl, (h9 b).pc]; rfl) (fun T10 h10 => ?_)
  -- cbz w2, 0x100e97c (taken)
  refine stJ_q837l h10 hlA 0xd970 (.cbz .W32 false (.gpr 2#5) 0xc#64) 0x100e97c#64 rfl
    (fun b => by rw [x_cbz32T _ _ _ (by rw [(h10 b).regs]; rfl) rfl, (h10 b).pc]; rfl)
    (fun T11 h11 => ?_)
  have F := fun b => rd_frame4 (m b) (SP + 0xffffffffffffffe0#64) (v b 29) (v b 30) (v b 19) (v b 20)
  -- ldp x19, x20, [sp, #0x10]
  refine stLdp h11 hlA hAl 0xd97c 19 20 16#64 0x100e980#64 rfl
    (fun b => (W3 b).rwN (w16 b)) (fun b => (W3 b).rwN (w24 b)) (fun T12 h12 => ?_)
  -- ldp x29, x30, [sp], #0x20
  refine stLdpPost h12 hlA hAl 0xd980 0x20#64 0x100e984#64 rfl
    (fun b => (W3 b).rwN (w0 b)) (fun b => (W3 b).rwN (w8 b)) (fun T13 h13 => ?_)
  have hSP : SP + 0xffffffffffffffe0#64 + 0x20#64 = SP := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero SP
  have H13 := fun b => (h13 b).cast_q837l rfl hSP rfl
    (vw_restore (v b) _ _ _ _ _ (F b).2.2.1 (F b).2.2.2 (F b).1 (F b).2.1)
  -- ret
  refine stJ_q837l H13 hlt 0xd984 (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (H13 b).regs, show vwRegs (v b) 30 = v b 30 from rfl, hr b])
    (fun T14 h14 => h T14 _ W3 h14)


end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_2
/-!
# q812 `__libc_free` (Brief M): the inlined `get_meta` and `get_nominal_size`

From `0x100b7f8` (after the prologue, `x0 = p`) through the in-band header, the group `meta`, its
`mem` back pointer, `last_idx`, the `avail_mask`/`freed_mask` checks, the `meta_area` check word,
the size-class checks and the nominal-size checks (`0x100b934`–`0x100b9cc`, `0x100bad4`–
`0x100bb18`), reading what `Q812Re.DF` describes, to `0x100b9d0` with `x19 = meta`,
`x20 = idx`, `x9 = last_idx`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


open Q812C (TR rd_wr upd AZ fsub64 fsub32 flog)
open Q812L2
open Q812Re (gBase)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A load of `sz` bytes at `ea` into `d`. -/
theorem sLd (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr w sz false (.gpr d) addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (m b).canRead ea sz.bytes = true)
    (hv : ∀ b, Q772.ldVal w ((m b).readSized sz false ea) = x b)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP (m b) (upd (v b) d (x b)) (ps b) (O b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (hd : (d == 31#5) = false := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hrS : ∀ b, (S b).mem.canRead ea sz.bytes = true := fun b => by rw [(hS b).mem]; exact hr b
  refine stL hS hlt o _ (X + 4#64) SP (fun b => (S b).regs.write d (x b))
    (fun b => upd (v b) d (x b)) [.memRead ea sz.bytes] hdec (fun b => ?_) (fun b j => ?_)
    (fun b => ?_) (Q772.clean_read _ _) h ha ho h4 hpv (by simp)
  · rw [Q772.exec_ldr (S b) w sz d addr ea (x b) hd (hal _) (hea b) (hrS b)
      (by rw [(hS b).mem]; exact hv b), (hS b).pc, ← (hS b).sp]
  · show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr, (hS b).regs]; rfl
  · exact Q772.eff_ldr _ _ w sz _ addr ea (hS b).dit (hal _) (by rw [hea b]) (hrS b)

/-- A conditional branch on known flags `p`. -/
theorem sBc {p : PState} (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (some p) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (cond : CondCode) (off Y : BitVec 64)
    (hdec : decode (Q772.word o) = some (.bCond cond off))
    (hY : (if ConditionHolds cond p = true then X + off else X + 4#64) = Y)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b) (v b) (some p) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  refine stJ_q837l hS hlt o (.bCond cond off) Y hdec (fun b => ?_) h ha ho h4 hpv (by simp)
  have hf := (hS b).fl p rfl
  have hpc := (hS b).pc
  rw [← hY]
  cases hc : ConditionHolds cond p
  · simp only [execInstPure, CpuState.advancePC, hf, hc, hpc]; rfl
  · simp only [execInstPure, CpuState.setPC, hf, hc, hpc]; rfl

end

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_10
/-!
# q812 `__libc_free` (Brief M): the entry checks and the prologue, `0x100b7d0`–`0x100b7f4`

`cbz x0` (not taken: `p ≠ 0`), `ands x5, x0, #0xf; b.eq` (taken: `p` is 16-aligned), then
`stp x29, x30, [sp, #-0x30]!; mov x29, sp; stp x19, x20, [sp, #0x10]; str x21, [sp, #0x20]`.
The first four instructions run at the entry stack pointer (`gst0`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A store at a stack pointer at most the entry's. -/
theorem gM0 (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (m' : Bool → Memory) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with mem := m' b, sp := SP', pc := Y })
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (hcode : ∀ b, Q772.Code (m' b))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m' b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst0 hS hle hra o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, rfl, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    hcode b⟩

/-- `stp x29, x30, [sp, #off]!` at the entry stack pointer. -/
theorem stpPre0 (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off)
      (((m b).write64 (SP + off) (v b 29)).write64 (SP + off + 8#64) (v b 30)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have r1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine gM0 hS hle hra o _ X' (SP + off) _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stpPre _ _ (hal' b) (r1 b) (r2 b), (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stpPre _ _ _ (hS b).dit (hal' b) (r1 b) (r2 b), (hS b).sp]
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

end

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_12
/-!
# q812 `__libc_free` (Brief M): the epilogue, the frame's reads, and memories of the two runs

* `pM_rd`: the five saved registers read back from the prologue's frame;
* `ML`: two memories agree outside `A`; kept by equal writes and by any writes inside `A`;
* `epiRun`: `ldp x19, x20, [sp, #0x10]; ldr x21, [sp, #0x20]; ldp x29, x30, [sp], #0x30; ret`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

/-! ## The frame -/

/-! ## Two runs' memories -/

section
variable {A : BitVec 64 → Prop} {m₁ m₂ : Memory}

theorem ML.w8 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 8) : ML A (m₁.write8 x v) (m₂.write8 x v) := by
  intro a ha
  rw [Q772.read8_write8, Q772.read8_write8]
  split
  · rfl
  · exact h a ha

theorem ML.w8in (h : ML A m₁ m₂) {x : BitVec 64} (hx : A x) (v₁ v₂ : BitVec 8) :
    ML A (m₁.write8 x v₁) (m₂.write8 x v₂) := by
  intro a ha
  rw [Q772.read8_write8, Q772.read8_write8]
  split
  · rename_i e; exact absurd (e ▸ hx) ha
  · exact h a ha

theorem ML.w64in (h : ML A m₁ m₂) {x : BitVec 64} (hx : Q772.InSet A x 8) (v₁ v₂ : BitVec 64) :
    ML A (m₁.write64 x v₁) (m₂.write64 x v₂) := by
  unfold Mem.write64
  exact (((((((h.w8in (hx 0 (by omega)) _ _).w8in (hx 1 (by omega)) _ _).w8in (hx 2 (by omega)) _ _).w8in
    (hx 3 (by omega)) _ _).w8in (hx 4 (by omega)) _ _).w8in (hx 5 (by omega)) _ _).w8in
    (hx 6 (by omega)) _ _).w8in (hx 7 (by omega)) _ _

end

/-! ## The epilogue -/

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_22
/-!
# q812 `__libc_free` (Brief M): the call to `nontrivial_free`

`callNF`: at `0x100b320` with `x0 = meta`, `x1 = idx`, `x30 = 0x100ba94`, the memory the prologue
and the header stores left, `ml2_nontrivialFreeOk_v2` applied to the vacated state
`sV st g idx (vHdr off)`, `L.eraseIdx idx`, no `meta` in flight; the caller's secrets with every
register but `x0`, `x1`, `x30` (and `x31` unless the caller's) and the flags secret, and the frame's bytes secret.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

theorem vmlock_img {a : BitVec 64} (h : InVmlock a) : InImage a := by
  unfold InVmlock InRange vmlockAddr at h; unfold InImage InRange
  have : (0x1011e20#64 : BitVec 64).toNat = 0x1011e20 := rfl
  have : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  omega

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_23
/-!
# q812 `__libc_free` (Brief M): the representation carried over byte by byte

`Ag m m' a` and the representation pieces under it (copied from `Q812My`, `Realloc3Y4`, which this
file does not import); `mrep_ag`, `mbody_ag`: `MRep`, `MBody` carried to a memory that agrees on the
allocator's regions, the image and the live blocks, with the permissions of `others` kept (the
`munmap` of a range off all of them, and stack writes).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812CF4

open Q812CF

theorem Ag.isRw {m m' : Memory} {a : BitVec 64} (h : Ag m m' a) (hr : IsRw m a) : IsRw m' a :=
  Q772.isRw_congr_q837l ⟨h.1, h.2.1⟩ hr

theorem bytesAt_ag {m m' : Memory} {P : BitVec 64 → Prop} (hP : ∀ a, P a → Ag m m' a)
    {a : BitVec 64} {bs : List (BitVec 8)} (h : ∀ i < bs.length, P (a + BitVec.ofNat 64 i))
    (hb : BytesAt m a bs) : BytesAt m' a bs := by
  intro i hi
  obtain ⟨h1, h2⟩ := hb i hi
  have := hP _ (h i hi)
  exact ⟨this.isRw h1, by rw [this.2.2]; exact h2⟩

theorem bytesAt_agO {m m' : Memory} (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → Ag m m' (G + BitVec.ofNat 64 y)) (x : Nat) {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, Q (x + i)) (hb : BytesAt m (G + BitVec.ofNat 64 x) bs) :
    BytesAt m' (G + BitVec.ofNat 64 x) bs :=
  bytesAt_ag (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨x + i, h i hi, add_ofNat_add_q837l _ _ _⟩) hb

theorem bytesAt_agO0 {m m' : Memory} (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → Ag m m' (G + BitVec.ofNat 64 y)) {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, Q i) (hb : BytesAt m G bs) : BytesAt m' G bs :=
  bytesAt_ag (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨i, h i hi, rfl⟩) hb

/-! ## Groups -/

theorem slotRep_ag {m m' : Memory} {g : GroupDesc} (F : GFacts g) {idx : Nat}
    (hidx : idx < g.slots.length)
    (hb : ∀ y, 12 + idx * g.stride ≤ y → y < 12 + idx * g.stride + g.stride →
      Ag m m' (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotRep m g (g.slots[idx]) idx) : SlotRep m' g (g.slots[idx]) idx := by
  have hbnd := F.slot idx hidx
  have hS := F.stride
  have hb' : ∀ y, (12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride) →
      Ag m m' (g.groupAddr + BitVec.ofNat 64 y) := fun y hy => hb y hy.1 hy.2
  generalize g.slots[idx] = sl at h hbnd ⊢
  cases sl with
  | free hdr =>
    cases hdr with
    | none =>
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h
    | some p =>
      obtain ⟨b3, off16⟩ := p
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h
  | userAlloc aid req off =>
    have hor := hbnd off req rfl
    dsimp only [SlotRep] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · unfold SlotPrefixRep at h1 ⊢
      split
      · rename_i h0
        rw [if_pos h0, sa_sub4] at h1; rw [sa_sub4]
        exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [ibHeaderBytes, len_leBytes16] at hi; omega⟩) h1
      · rename_i h0
        rw [if_neg h0, sa_sub4, sa_off_sub4] at h1; rw [sa_sub4, sa_off_sub4]
        exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1.1,
          bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [ibHeaderBytes, len_leBytes16] at hi; omega⟩) h1.2⟩
    · unfold SlotSuffixRep at h2 ⊢
      rw [sa_off, se_sub5] at *
      split
      · trivial
      · rename_i h0; rw [if_neg h0] at h2
        split
        · rename_i h1'; rw [if_pos h1'] at h2
          exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2
        · rename_i h1'; rw [if_neg h1'] at h2
          split
          · rename_i h2'; rw [if_pos h2'] at h2
            exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32_q837l] at hi; omega⟩) h2
          · rename_i h2'; rw [if_neg h2'] at h2
            exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2.1,
              bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32_q837l] at hi; omega⟩) h2.2⟩
  | nestedGroup cid preq off =>
    have hor := hbnd off preq rfl
    dsimp only [SlotRep] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · unfold SlotPrefixRep at h1 ⊢
      split
      · rename_i h0
        rw [if_pos h0, sa_sub4] at h1; rw [sa_sub4]
        exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1
      · rename_i h0
        rw [if_neg h0, sa_sub4, sa_off_sub4] at h1; rw [sa_sub4, sa_off_sub4]
        exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1.1,
          bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1.2⟩
    · unfold SlotSuffixRep at h2 ⊢
      rw [sa_off, se_sub5] at *
      split
      · trivial
      · rename_i h0; rw [if_neg h0] at h2
        split
        · rename_i h1'; rw [if_pos h1'] at h2
          exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2
        · rename_i h1'; rw [if_neg h1'] at h2
          split
          · rename_i h2'; rw [if_pos h2'] at h2
            exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32_q837l] at hi; omega⟩) h2
          · rename_i h2'; rw [if_neg h2'] at h2
            exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2.1,
              bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32_q837l] at hi; omega⟩) h2.2⟩

/-- A group whose footprint and `meta` agree. -/
theorem groupRep_ag {m m' : Memory} {g : GroupDesc} (F : GFacts g)
    (hb : ∀ y, y < fpLen g → Ag m m' (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 → Ag m m' (g.metaAddr + BitVec.ofNat 64 y))
    (h : GroupRep m g) : GroupRep m' g := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hfp := F.fp
  have hS := F.stride
  have hm' : ∀ y, y < 40 → Ag m m' (g.metaAddr + BitVec.ofNat 64 y) := hm
  have hb' : ∀ y, y < fpLen g → Ag m m' (g.groupAddr + BitVec.ofNat 64 y) := hb
  have a8 := hb 8 (by omega)
  simp only [BitVec.ofNat] at a8
  refine ⟨bytesAt_agO0 _ hm' (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h1,
    bytesAt_agO _ hm' 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h2,
    bytesAt_agO _ hm' 16 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h3,
    bytesAt_agO _ hm' 24 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h4,
    bytesAt_agO _ hm' 28 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h5,
    bytesAt_agO _ hm' 32 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h6,
    bytesAt_agO0 _ hb' (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h7,
    (hb 8 (by omega)).isRw h8, by rw [(hb 8 (by omega)).2.2]; exact h9,
    ?_, fun idx hidx => slotRep_ag F hidx (fun y y1 y2 => hb y (by
      have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; omega)
      omega)) (h11 idx hidx), ?_, ?_⟩
  · intro i hi
    have := (hb (9 + i) (by omega))
    rw [← add_ofNat_add_q837l] at this
    exact this.isRw (h10 i hi)
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    have ht := F.top hpos
    have hfl : fpLen g = g.mapPages * 4096 := by unfold fpLen; simp [hpos]
    refine ⟨bytesAt_agO _ hb' _ (fun i hi => by simp at hi; omega) e1, fun i hi => ?_⟩
    exact (hb i (by omega)).isRw (e2 i hi)
  · intro h0 hlt
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact bytesAt_agO _ hb' _ (fun i hi => by simp at hi; omega) (h13 h0 hlt)

theorem metaAreaRep_ag {m m' : Memory} {st : MallocngState} (hsi : StateInv st)
    {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas)
    (hpv : ∀ y, y < 4096 → (m'.perm (ma.base + BitVec.ofNat 64 y) = m.perm (ma.base + BitVec.ofNat 64 y) ∧
      m'.vmMeta (ma.base + BitVec.ofNat 64 y) = m.vmMeta (ma.base + BitVec.ofNat 64 y)))
    (hag : ∀ y, y < 24 → Ag m m' (ma.base + BitVec.ofNat 64 y))
    (h : MetaAreaRep m st.secret ma) : MetaAreaRep m' st.secret ma := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun i hi => Q772.isRw_congr_q837l (hpv i hi) (h1 i hi),
    bytesAt_agO0 _ hag (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h2,
    fun hn => bytesAt_agO _ hag 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (h3 hn),
    bytesAt_agO _ hag 16 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h4⟩


/-! ## `MRep` and `MBody` byte by byte -/

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.L2Mmap
/-!
# q812 level 2: the `mmap` wrapper in both runs (Brief K, item 3)

The instruction lemmas of musl's `mmap` (`0x100d114`), the kernel's non-fixed anonymous `mmap`
outcome (`mmap_place`), and `mmapRun`: the non-`MAP_FIXED` path in both runs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-! ## Instructions -/

theorem x_tst5 (u : State) :
    execInstPure (.logicalImm .W64 .ANDS .xzr (.gpr 5#5) 0xfff#64) u
      = { u with pstate := tstP (u.regs.read 5#5 &&& 0xfff#64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, tstP]

theorem c_ne_tst (x : BitVec 64) (h : x = 0#64) : ConditionHolds .NE (tstP x) = false := by
  subst h; rfl

theorem x_movImm (u : State) :
    execInstPure (.logicalImm .W64 .ORR (.gpr 0#5) .xzr 0x7ffffffffffffffe#64) u
      = { u with regs := u.regs.write 0 0x7ffffffffffffffe#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem x_cmp0 (u : State) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0#12 false) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 20#5) (~~~0#64) true).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]

theorem x_ccmn (u : State) :
    execInstPure (.condCompareImm .W64 false (.gpr 0#5) 1#5 0#4 .EQ) u
      = { u with pstate := (if ConditionHolds .EQ u.pstate = true then
          (AddWithCarry64 (u.regs.read 0#5) 1#64 false).2 else PState.ofBits4 0#4), pc := u.pc + 4#64 } := by
  simp only [execInstPure, execCondCompare]
  split
  · simp [CpuState.readReg, CpuState.readReg64, evalAddSub, CpuState.setPState, CpuState.advancePC, *]
  · simp [CpuState.setPState, CpuState.advancePC, *]

/-! ## The kernel's non-fixed anonymous `mmap` -/

theorem c_ne_ccmn (y x : BitVec 64) (hx : x.toNat < 2 ^ 48) :
    ConditionHolds .NE (if ConditionHolds .EQ (AddWithCarry64 y (~~~0#64) true).2 = true then
      (AddWithCarry64 x 1#64 false).2 else PState.ofBits4 0#4) = true := by
  split
  · unfold ConditionHolds AddWithCarry64
    simp only [Bool.false_eq_true, if_false]
    simp
    intro e
    have := congrArg BitVec.toNat e
    simp at this
    omega
  · rfl

theorem rd_frame6 (m : Memory) (A v0 v8 v16 v24 v32 v40 : BitVec 64) :
    let M := (((((m.write64 A v0).write64 (A + 8#64) v8).write64 (A + 16#64) v16).write64
      (A + 16#64 + 8#64) v24).write64 (A + 32#64) v32).write64 (A + 32#64 + 8#64) v40
    M.read64 A = v0 ∧ M.read64 (A + 8#64) = v8 ∧ M.read64 (A + 16#64) = v16 ∧
      M.read64 (A + 16#64 + 8#64) = v24 ∧ M.read64 (A + 32#64) = v32 ∧
      M.read64 (A + 32#64 + 8#64) = v40 := by
  intro M
  refine ⟨?_, ?_, ?_, ?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffd8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]

theorem zx_def (x : BitVec 64) : zx x = (x.setWidth 32).setWidth 64 := rfl

attribute [local irreducible] sxtwV zx

theorem restore6 (w t : BitVec 5 → BitVec 64) (y19 y20 y21 y22 y29 y30 : BitVec 64)
    (hw : ∀ j, j ≠ 19#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 22#5 → j ≠ 29#5 → j ≠ 30#5 → w j = t j)
    (h19 : y19 = t 19#5) (h20 : y20 = t 20#5) (h21 : y21 = t 21#5) (h22 : y22 = t 22#5)
    (h29 : y29 = t 29#5) (h30 : y30 = t 30#5) (j : BitVec 5) :
    upd (upd (upd (upd (upd (upd w 19#5 y19) 20#5 y20) 21#5 y21) 22#5 y22) 29#5 y29) 30#5 y30 j = t j := by
  simp only [upd_apply]
  by_cases a30 : j = 30#5
  · subst a30; simp [h30]
  by_cases a29 : j = 29#5
  · subst a29; simp [h29]
  by_cases a22 : j = 22#5
  · subst a22; simp [h22]
  by_cases a21 : j = 21#5
  · subst a21; simp [h21]
  by_cases a20 : j = 20#5
  · subst a20; simp [h20]
  by_cases a19 : j = 19#5
  · subst a19; simp [h19]
  simp only [a30, a29, a22, a21, a20, a19, if_false]
  exact hw j a19 a20 a21 a22 a29 a30

end Q812L2
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_A
/-!
# q812 `__malloc_alloc_meta` (Brief R): the call's context and its stop

* `APre`, `APost`: the contract's pre- and postcondition (`ml2_allocMetaOk_v3`);
* `AC`: what both runs have at the entry;
* `QA`: the stop condition `ctCallOut_of_treach` asks;
* `finalA`: `QA` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem AC.anl (c : AC env p s) (b : Bool) : AvailNotLazy (s b) p.st := (c.pre b).2.1
theorem AC.sec (c : AC env p s) (b : Bool) : MSecPre env p (s b) := (c.pre b).2.2.2.1

theorem AC.sp (c : AC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

theorem AC.x30 (c : AC env p s) (b : Bool) : (s b).regs.read 30 = (s false).regs.read 30 := by
  cases b
  · rfl
  · exact (c.low.1 30 (c.sec false).2.1).symm

theorem AC.ra_ne (c : AC env p s) (b : Bool) (X : BitVec 64) (h1 : 0x100bb2c ≤ X.toNat)
    (h2 : X.toNat < 0x100be24) : X ≠ (s b).regs.read 30 := by
  intro e
  have := c.ra b
  rw [← e] at this
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at this
  rcases this with rfl | rfl
  · simp at h2
  · simp at h2

theorem heapStatic_not_frozen {a : BitVec 64} (h : HeapStatic a) : ¬ FrozenStatic a := by
  intro hf
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at h
  simp only [FrozenStatic, InGot, InRange, libcAddr, InVmlock, vmlockAddr, InThreadDesc,
    threadDescAddr, gotAddr, gotLen] at hf
  have e1 : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl
  have e2 : (0x1011000#64 : BitVec 64).toNat = 0x1011000 := rfl
  have e3 : (0x1011004#64 : BitVec 64).toNat = 0x1011004 := rfl
  rcases h with h | h | h <;> rcases hf with f | f | f | ⟨f, -⟩ <;> simp_all <;> omega

theorem heapStatic_not_got {a : BitVec 64} (h : HeapStatic a) : ¬ InGot a := fun hg =>
  heapStatic_not_frozen h (Or.inl hg)

/-- The image stays loaded when every changed byte off the image was unmapped or not frozen,
and inside the image only the allocator's read-write static data changes. -/
theorem imageLoaded_img {s s' : State} (h : ImageLoaded s)
    (himg : ∀ a, InImage a → s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a ∧
      (¬ HeapStatic a → s'.mem.read8 a = s.mem.read8 a))
    (hfz : ∀ a, ¬ InImage a → ¬ Ag s.mem s'.mem a → ∀ q, s.mem.perm a = some q → q.frozen = false)
    (hrw : ∀ a, HeapStatic a → IsRw s.mem a) :
    ImageLoaded s' := by
  have key : ∀ a q, s.mem.perm a = some q → q.frozen = true → ¬ InGot a → Ag s.mem s'.mem a := by
    intro a q hq hf hg
    by_cases hi : InImage a
    · obtain ⟨h1, h2, h3⟩ := himg a hi
      refine ⟨h1, h2, h3 fun hs => ?_⟩
      have := (hrw a hs).1
      rw [this] at hq
      cases hq; exact absurd hf (by decide)
    · exact Classical.byContradiction fun hn => by
        have := hfz a hi hn q hq
        rw [hf] at this; cases this
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    by_cases hg : InGot (r.start + BitVec.ofNat 64 i)
    · obtain ⟨h1, h2, h3⟩ := himg _ (Q812W2.img_got hg)
      exact ⟨h1.trans a, Q812W2.mr_of h1 h2 b, (h3 (fun hs => heapStatic_not_got hs hg)).trans c⟩
    · have hg' := key _ _ a hfr hg
      exact ⟨hg'.1.trans a, Q812W2.mr_of hg'.1 hg'.2.1 b, hg'.2.2.trans c⟩
  · obtain ⟨a, b, c⟩ := h.2 i hi
    have hg : InGot (gotAddr + BitVec.ofNat 64 i) := by
      have hi' : i < 0x68 := hi
      unfold InGot
      rw [Q772.toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
      exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩
    obtain ⟨h1, h2, h3⟩ := himg _ (Q812W2.img_got hg)
    exact ⟨h1.trans a, Q812W2.mr_of h1 h2 b, (h3 (fun hs => heapStatic_not_got hs hg)).trans c⟩

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_B
/-!
# q812 `__malloc_alloc_meta` (Brief R): words, slots and rings

Generic word facts (`u64_w64`, `u32_w32`, `bytesAt_wrote`), the geometry of carved `meta` slots
(`SlotOf`: 40-byte slots of distinct addresses are apart, off every `meta_area` header, inside a
`meta_area` page, off groups' mappings, live blocks, `others` and the image), and the free ring with
its head removed (`ringPrev_tail`, `ringNext_tail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag)

/-! ## Words -/

theorem u32_w32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Q772.RwN m a 4) :
    U32At (m.write32 a v) a v := by
  intro i hi
  have hi4 : i < 4 := by simpa [leBytes32] using hi
  refine ⟨(Q772.Wrote.w32 (A := fun _ => True) v (fun _ _ => trivial) h).isRw_q837l (h i hi4), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.write32
  rcases this with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

theorem bytesAt_wrote {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (W : Q772.Wrote A m m') (h : ∀ i, i < bs.length → ¬ A (a + BitVec.ofNat 64 i))
    (hb : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨W.isRw_q837l (hb i hi).1, by rw [W.rd _ (h i hi)]; exact (hb i hi).2⟩

theorem u32_rwN {m : Memory} {a : BitVec 64} {v : BitVec 32} (h : U32At m a v) : Q772.RwN m a 4 :=
  fun i hi => (h i (by rw [len_leBytes32_q837l]; exact hi)).1

/-! ## Ranges -/

/-! ## Carved `meta` slots -/

theorem ma_nat {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas) :
    ma.base.toNat % 4096 = 0 ∧ 65536 ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 ∧
      ma.carvedSlots ≤ 101 := by
  obtain ⟨-, h2, h3, h4, h5⟩ := si_metaAreas hsi ma hma
  unfold PURE_MMAP_MIN_ADDR at h3; unfold PURE_USER_VA_LIMIT at h4; unfold META_AREA_NSLOTS at h5
  exact ⟨h2, h3, h4, h5⟩

theorem SlotOf.at {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (h : SlotOf st x) :
    SlotAt st x := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  exact ⟨ma, hma, k, by have := (ma_nat hsi hma).2.2.2; omega, rfl⟩

theorem slot_nat {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (h : SlotAt st x) :
    ∃ ma k, SlotNat st x ma k := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  obtain ⟨h2, h3, h4, h5⟩ := ma_nat hsi hma
  exact ⟨ma, k, ⟨hma, hk, by rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega, h2, h3, h4⟩⟩

theorem pages_apart {a b : Nat} (ha : a % 4096 = 0) (hb : b % 4096 = 0) (h : a ≠ b) :
    a + 4096 ≤ b ∨ b + 4096 ≤ a := by
  have e1 := Nat.div_add_mod a 4096
  have e2 := Nat.div_add_mod b 4096
  have : a / 4096 ≠ b / 4096 := fun e => h (by omega)
  rcases Nat.lt_or_gt_of_ne this with h1 | h1 <;> omega

theorem slot_sep {st : MallocngState} (hsi : StateInv st) {x y : BitVec 64} (hx : SlotAt st x)
    (hy : SlotAt st y) (hne : x ≠ y) {a : BitVec 64} (ha : InRange x 40 a) : ¬ InRange y 40 a := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  obtain ⟨mb, j, Y⟩ := slot_nat hsi hy
  intro hb
  unfold InRange at ha hb
  have hxy : x.toNat ≠ y.toNat := fun e => hne (BitVec.eq_of_toNat_eq e)
  have := X.eq; have := Y.eq; have := X.klt; have := Y.klt
  by_cases hb : ma.base.toNat = mb.base.toNat
  · omega
  · have := pages_apart X.al Y.al hb; omega

theorem slot_hdr {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x)
    {mb : MetaAreaDesc} (hmb : mb ∈ st.metaAreas) {i : Nat} (hi : i < 24) :
    ¬ InRange x 40 (mb.base + BitVec.ofNat 64 i) := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  obtain ⟨h2, h3, h4, h5⟩ := ma_nat hsi hmb
  intro hb
  unfold InRange at hb
  rw [toNat_add_ofNat_q837l _ _ (by omega)] at hb
  have := X.eq; have := X.klt
  by_cases hb' : ma.base.toNat = mb.base.toNat
  · omega
  · have := pages_apart X.al h2 hb'; omega

theorem slot_meta {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x)
    {a : BitVec 64} (ha : InRange x 40 a) : InMetaArea st a := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  refine ⟨ma, X.mem, ?_⟩
  unfold InRange at ha ⊢
  have := X.eq; have := X.klt
  omega

/-- A slot's bytes are off the groups' mappings, the live blocks, `others` and the image. -/
theorem slot_off {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {x : BitVec 64}
    (hx : SlotAt st x) {a : BitVec 64} (ha : InRange x 40 a) :
    ¬ InTopGroup st a ∧ ¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a := by
  have hm := slot_meta hsi hx ha
  have hreg : InMRegion st rs a := Or.inr (Or.inl hm)
  refine ⟨fun ht => ?_, meta_noLive hsi hsep habs hm, (hsep.1 a hreg).2.2.1, (hsep.1 a hreg).2.2.2⟩
  have h3 := hsep.2.2.1 a ht
  rcases hsep.2.2.2.2.2.1 a hm with h | h
  · exact h3.1 h
  · exact h3.2 h

theorem slot_ne0 {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x) :
    65536 + 24 ≤ x.toNat ∧ x.toNat + 40 ≤ 2 ^ 48 := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  have := X.eq; have := X.klt; have := X.lo; have := X.hi
  omega

/-- A group's `meta` is a carved slot. -/
theorem group_slotOf {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups) :
    SlotOf st g.metaAddr := by
  obtain ⟨_, _, h, _⟩ := si_wf hsi g hg
  exact h

theorem group_slot {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups) :
    SlotAt st g.metaAddr := (group_slotOf hsi hg).at hsi

/-- A free ring entry is a carved slot. -/
theorem ring_slotOf {st : MallocngState} (hsi : StateInv st) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) : SlotOf st x :=
  (si_freeMeta hsi x hx).2

theorem ring_slot {st : MallocngState} (hsi : StateInv st) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) : SlotAt st x := (ring_slotOf hsi hx).at hsi

/-- A group's footprint is in a group mapping. -/
theorem group_fp {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {y : Nat} (hy : y < fpLen g) : InTopGroup st (g.groupAddr + BitVec.ofNat 64 y) := by
  have F := gfacts (si_wf hsi g hg)
  have hyN : (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
    toNat_add_ofNat_q837l _ _ (by have := F.bound; omega)
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [hyN]; omega
  exact fp_top hsi _ g hg (Nat.lt_succ_self _) hfp

/-! ## The free ring without its head -/

theorem getD_cons_succ {α : Type} (h : α) (t : List α) (i : Nat) (d : α) :
    (h :: t).getD (i + 1) d = t.getD i d := by
  simp [List.getD]

theorem ringPrev_tail (h : BitVec 64) (t : List (BitVec 64)) (i : Nat) (h1 : 1 ≤ i)
    (h2 : i < t.length) : ringPrev (h :: t) (i + 1) = ringPrev t i := by
  unfold ringPrev
  have ht : t.isEmpty = false := by
    cases t with
    | nil => simp at h2
    | cons _ _ => rfl
  simp only [List.isEmpty_cons, ht, Bool.false_eq_true, if_false, List.length_cons]
  rw [show (i + 1 + (t.length + 1) - 1) % (t.length + 1) = (i - 1) + 1 by
      rw [show i + 1 + (t.length + 1) - 1 = i + (t.length + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega,
    getD_cons_succ, show (i + t.length - 1) % t.length = i - 1 by
      rw [show i + t.length - 1 = (i - 1) + t.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]]

theorem ringNext_tail (h : BitVec 64) (t : List (BitVec 64)) (i : Nat)
    (h2 : i + 1 < t.length) : ringNext (h :: t) (i + 1) = ringNext t i := by
  unfold ringNext
  have ht : t.isEmpty = false := by
    cases t with
    | nil => simp at h2
    | cons _ _ => rfl
  simp only [List.isEmpty_cons, ht, Bool.false_eq_true, if_false, List.length_cons]
  rw [Nat.mod_eq_of_lt (show i + 1 + 1 < t.length + 1 by omega), getD_cons_succ,
    Nat.mod_eq_of_lt (show i + 1 < t.length by omega)]

theorem ringPrev_zero (t : List (BitVec 64)) (ht : t ≠ []) :
    ringPrev t 0 = t.getD (t.length - 1) 0#64 := by
  unfold ringPrev
  have : t.isEmpty = false := by
    cases t with
    | nil => exact absurd rfl ht
    | cons _ _ => rfl
  simp only [this, Bool.false_eq_true, if_false, Nat.zero_add]
  rw [Nat.mod_eq_of_lt (by cases t with
    | nil => exact absurd rfl ht
    | cons _ _ => simp)]

theorem ringNext_last (t : List (BitVec 64)) (ht : t ≠ []) :
    ringNext t (t.length - 1) = t.getD 0 0#64 := by
  unfold ringNext
  have hl : 0 < t.length := by
    cases t with
    | nil => exact absurd rfl ht
    | cons _ _ => simp
  have : t.isEmpty = false := by
    cases t with
    | nil => exact absurd rfl ht
    | cons _ _ => rfl
  simp only [this, Bool.false_eq_true, if_false]
  rw [show t.length - 1 + 1 = t.length by omega, Nat.mod_self]

theorem ringPrev_head (h : BitVec 64) (t : List (BitVec 64)) (ht : t ≠ []) :
    ringPrev (h :: t) 0 = t.getD (t.length - 1) 0#64 := by
  unfold ringPrev
  simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.length_cons, Nat.zero_add]
  have hl : 0 < t.length := by
    cases t with
    | nil => exact absurd rfl ht
    | cons _ _ => simp
  rw [show t.length + 1 - 1 = (t.length - 1) + 1 by omega, Nat.mod_eq_of_lt (by omega),
    getD_cons_succ]

theorem ringNext_head (h : BitVec 64) (t : List (BitVec 64)) (ht : t ≠ []) :
    ringNext (h :: t) 0 = t.getD 0 0#64 := by
  unfold ringNext
  have hl : 0 < t.length := by
    cases t with
    | nil => exact absurd rfl ht
    | cons _ _ => simp
  simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.length_cons, Nat.zero_add]
  rw [Nat.mod_eq_of_lt (by omega), getD_cons_succ]

theorem ringNext_single (h : BitVec 64) : ringNext [h] 0 = h := by
  unfold ringNext; simp

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_C
/-!
# q812 `__malloc_alloc_meta` (Brief R): what the call keeps

The bytes `__malloc_alloc_meta` changes (`W`) lie off the groups' mappings and live blocks, in the
image only in `__malloc_context`'s first `0x50` bytes and its `brk` word, and off every group's
`meta`. Then the groups, the live blocks, `MAnon`, the `libc` words and the rest of the context
carry over (`keepParts`), and `CtxRep` follows from its mutable words (`ctxRep_mod`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag bytesAt_ag bytesAt_agO bytesAt_agO0 groupRep_ag)

theorem ctxMut_static {a : BitVec 64} (h : CtxMut a) : HeapStatic a := by
  unfold CtxMut at h; unfold HeapStatic
  left
  simp only [InRange, mallocCtxAddr] at h ⊢
  bv_omega

theorem libc_not_mut {a : BitVec 64} (h : InRange libcAddr 0x68 a) : ¬ CtxMut a := by
  unfold CtxMut; simp only [InRange, libcAddr, mallocCtxAddr] at *
  have : (0x1011218#64 + 0x398#64 : BitVec 64).toNat = 0x1011218 + 0x398 := rfl
  rw [this]; have : (0x1010f78#64 : BitVec 64).toNat = 0x1010f78 := rfl
  have : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl
  omega

/-- The parts of `MBody` that only need the groups, live blocks and static words kept. -/
theorem keepParts {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s₀ s : State} {W : BitVec 64 → Prop} (hsi : StateInv st)
    (hb : MBody env L st rs fl s₀) (hW : WOk env L st W)
    (hag : ∀ a, ¬ W a → Ag s₀.mem s.mem a)
    (hpo : ∀ a, env.others a → s.mem.perm a = s₀.mem.perm a) :
    (∀ g ∈ st.groups, GroupRep s.mem g) ∧ HeapLive env L s ∧ MAnon s st ∧ OthersMapped env s ∧
      s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, x1, x2, x3, x4, x5, x6, l3, l48⟩ := hb
  have himg : ∀ a, InImage a → ¬ CtxMut a → Ag s₀.mem s.mem a := fun a hi hc =>
    hag a (fun hw => hc (hW.img a hw hi))
  have htop : ∀ a, InTopGroup st a → Ag s₀.mem s.mem a := fun a ht =>
    hag a (fun hw => hW.top a hw ht)
  refine ⟨fun g hg => ?_, ⟨hlive.1, fun f hf => ?_⟩, fun g hg hm i hi => ?_, fun a ha => ?_, ?_, ?_⟩
  · have F := gfacts (si_wf hsi g hg)
    exact groupRep_ag F (fun y hy => htop _ (group_fp hsi hg hy))
      (fun y hy => hag _ (hW.gm g hg y hy)) (hrep.2.2.2.1 g hg)
  · refine ⟨(hlive.2 f hf).1, fun a ha => ?_⟩
    obtain ⟨y1, y2, y3⟩ := (hlive.2 f hf).2 a ha
    exact ⟨(hag a (fun hw => hW.live a hw ⟨f, hf, ha⟩)).isRw y1, y2, y3⟩
  · have F := gfacts (si_wf hsi g hg)
    have hfl : fpLen g = g.mapPages * 4096 := by unfold fpLen; simp [hm]
    rw [Q812X3.isAnon_congr (htop _ (group_fp hsi hg (by omega))).2.1]
    exact x1 g hg hm i hi
  · rw [hpo a ha]; exact x2 a ha
  · have hl : InRange libcAddr 0x68 (libcAddr + 3#64) := by
      simp only [InRange, libcAddr]; decide
    rw [(himg _ (libc_image hl) (libc_not_mut hl)).2.2]; exact l3
  · rw [readLe_congr 8 _ (fun j hj => (himg _ (libc_image (libc_in j 48 (by omega)))
      (libc_not_mut (libc_in j 48 (by omega)))).2.2)]
    exact l48

/-- `CtxRep` from its mutable words, the rest of the context kept. -/
theorem ctxRep_mod {m m' : Memory} {st st' : MallocngState} (h : CtxRep m st)
    (hS : AllocMetaSame st st')
    (hag : ∀ a, HeapStatic a → ¬ CtxMut a → Ag m m' a)
    (f0 : U64At m' mallocCtxAddr st'.secret)
    (f8 : U32At m' (mallocCtxAddr + 0x08#64) (BitVec.ofNat 32 st'.initDone))
    (fc : U32At m' (mallocCtxAddr + 0x0c#64) (BitVec.ofNat 32 st'.mmapCounter))
    (f10 : U64At m' (mallocCtxAddr + 0x10#64) (st'.freeMetaRing.headD 0#64))
    (f18 : U64At m' (mallocCtxAddr + 0x18#64) st'.availMeta)
    (f20 : U64At m' (mallocCtxAddr + 0x20#64) (BitVec.ofNat 64 st'.availMetaCount))
    (f28 : U64At m' (mallocCtxAddr + 0x28#64) (BitVec.ofNat 64 st'.availMetaAreas))
    (f30 : U64At m' (mallocCtxAddr + 0x30#64) (BitVec.ofNat 64 st'.metaAllocShift))
    (f38 : U64At m' (mallocCtxAddr + 0x38#64) st'.metaAreaHead)
    (f40 : U64At m' (mallocCtxAddr + 0x40#64) st'.metaAreaTail)
    (f48 : U64At m' (mallocCtxAddr + 0x48#64) st'.availMetaAreaBrk)
    (f398 : U64At m' (mallocCtxAddr + 0x398#64) st'.ctxBrk) :
    CtxRep m' st' := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hS
  have hA : ∀ a, (InRange (mallocCtxAddr + 0x50#64) 0x348 a ∨
      InRange mallocLockAddr 4 a ∨ InRange mallocReplacedAddr 4 a) → Ag m m' a := by
    intro a ha
    refine hag a ?_ ?_
    · simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at ha ⊢
      bv_omega
    · simp only [CtxMut, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at ha ⊢
      bv_omega
  have ahm : ∀ sc, activeHeadMeta st' sc = activeHeadMeta st sc := by
    intro sc; unfold activeHeadMeta; rw [e1, e2]
  refine ⟨f0, f8, fc, f10, f18, f20, f28, f30, f38, f40, f48, fun sc hsc => ?_, fun sc hsc => ?_,
    fun i hi => ?_, fun i hi => ?_, ?_, ?_, f398, ?_, ?_⟩
  all_goals first
    | (rw [ahm]; refine bytesAt_ag hA ?_ (c12 sc hsc))
    | (rw [e3]; refine bytesAt_ag hA ?_ (c13 sc hsc))
    | (rw [e4]; refine bytesAt_ag hA ?_ (c14 i hi))
    | (rw [e5]; refine bytesAt_ag hA ?_ (c15 i hi))
    | (rw [e6]; refine bytesAt_ag hA ?_ c16)
    | refine bytesAt_ag hA ?_ c17
    | refine bytesAt_ag hA ?_ c19
    | refine bytesAt_ag hA ?_ c20
  all_goals
    intro j hj
    simp only [len_leBytes64_q837l, len_leBytes32_q837l, List.length_cons, List.length_nil,
      List.length_replicate] at hj
    simp only [InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    bv_omega

/-- A word kept by `Ag` outside `W`. -/
theorem u64_keep {m m' : Memory} {W : BitVec 64 → Prop} (hag : ∀ a, ¬ W a → Ag m m' a)
    {x v : BitVec 64} (hx : ∀ i, i < 8 → ¬ W (x + BitVec.ofNat 64 i)) (h : U64At m x v) :
    U64At m' x v :=
  bytesAt_ag (P := fun a => ¬ W a) hag (fun i hi => hx i (by rw [len_leBytes64_q837l] at hi; exact hi)) h

theorem u32_keep {m m' : Memory} {W : BitVec 64 → Prop} (hag : ∀ a, ¬ W a → Ag m m' a)
    {x : BitVec 64} {v : BitVec 32} (hx : ∀ i, i < 4 → ¬ W (x + BitVec.ofNat 64 i))
    (h : U32At m x v) : U32At m' x v :=
  bytesAt_ag (P := fun a => ¬ W a) hag (fun i hi => hx i (by rw [len_leBytes32_q837l] at hi; exact hi)) h

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_D
/-!
# q812 `__malloc_alloc_meta` (Brief R): the free ring's head handed out (representation)

`popBody`: from the free ring `h :: t`, the head `h` taken off: its neighbours relinked
(`t[0].prev = t.last`, `t.last.next = t[0]`), the context's ring head `t.headD 0`, and `h`'s
`prev`/`next` zeroed. The pure state is `st` with ring `t`, and `h` is in flight.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag bytesAt_ag bytesAt_agO bytesAt_agO0 metaAreaRep_ag )

theorem slot_word {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x)
    {o n : Nat} (ho : o + n ≤ 40) {a : BitVec 64} (ha : InRange (x + BitVec.ofNat 64 o) n a) :
    InRange x 40 a := by
  have := slot_ne0 hsi hx
  unfold InRange at *; rw [toNat_add_ofNat_q837l _ _ (by omega)] at ha; omega

theorem word_apart {st : MallocngState} (hsi : StateInv st) {x y : BitVec 64} (hx : SlotAt st x)
    (hy : SlotAt st y) {o1 o2 n1 n2 : Nat} (h1 : o1 + n1 ≤ 40) (h2 : o2 + n2 ≤ 40)
    (hne : x ≠ y ∨ o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) {a : BitVec 64}
    (ha : InRange (x + BitVec.ofNat 64 o1) n1 a) : ¬ InRange (y + BitVec.ofNat 64 o2) n2 a := by
  intro hb
  by_cases e : x = y
  · subst e
    have := slot_ne0 hsi hx
    unfold InRange at ha hb; rw [toNat_add_ofNat_q837l _ _ (by omega)] at ha hb
    rcases hne with h | h | h
    · exact h rfl
    · omega
    · omega
  · exact slot_sep hsi hx hy e (slot_word hsi hx h1 ha) (slot_word hsi hy h2 hb)

theorem ctx_in (c k o : Nat) (hc : c + k ≤ 0x3a0) (ho : o < 0x3a0) :
    InRange (mallocCtxAddr + BitVec.ofNat 64 c) k (mallocCtxAddr + BitVec.ofNat 64 o) ↔
      c ≤ o ∧ o < c + k := by
  have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
  unfold InRange
  rw [toNat_add_ofNat_q837l _ _ (by omega), toNat_add_ofNat_q837l _ _ (by omega), e]
  omega

theorem add0 (x : BitVec 64) : x = x + BitVec.ofNat 64 0 := by simp

theorem getD_mem {t : List (BitVec 64)} {i : Nat} (hi : i < t.length) : t.getD i 0#64 ∈ t := by
  have : t.getD i 0#64 = t[i] := by simp [List.getD, hi]
  rw [this]; exact List.getElem_mem hi

theorem getD_eq {t : List (BitVec 64)} {i : Nat} (hi : i < t.length) : t.getD i 0#64 = t[i] := by
  simp [List.getD, hi]

theorem len_pos {t : List (BitVec 64)} (ht : t ≠ []) : 0 < t.length := by
  cases t with
  | nil => exact absurd rfl ht
  | cons _ _ => simp

theorem popBody {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s₀ s : State} {h : BitVec 64} {t : List (BitVec 64)}
    (hsi : StateInv st) (hb : MBody env L st rs fl s₀) (hring : st.freeMetaRing = h :: t)
    (hos : s.os = s₀.os)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hrd : ∀ a, ¬ PopW h t a → ¬ env.others a → s.mem.read8 a = s₀.mem.read8 a)
    (hc : U64At s.mem (mallocCtxAddr + 0x10#64) (t.headD 0#64))
    (hz0 : U64At s.mem h 0#64) (hz8 : U64At s.mem (h + 8#64) 0#64)
    (hn : t ≠ [] → U64At s.mem (t.getD 0 0#64) (t.getD (t.length - 1) 0#64) ∧
      U64At s.mem (t.getD (t.length - 1) 0#64 + 8#64) (t.getD 0 0#64)) :
    StateInv { st with freeMetaRing := t } ∧
      MBody env L { st with freeMetaRing := t } rs (fl ++ [h]) s := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, x1, x2, x3, x4, x5, x6, l3, l48⟩ := hb
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hbrk, hbs⟩ := hrep
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  have hsi : StateInv st := ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16,
    i17, i18, i19, i20, i21, i22, i23, i24, i25, i26, i27, i28⟩
  have hinit : st.initDone ≠ 0 := fun h0 => by rw [(i7 h0).1] at hring; cases hring
  have hnd : (h :: t).Nodup := hring ▸ i19
  have hht : h ∉ t := (List.nodup_cons.1 hnd).1
  have htnd : t.Nodup := (List.nodup_cons.1 hnd).2
  have memR : ∀ x, x = h ∨ x ∈ t → x ∈ st.freeMetaRing := fun x hx => by
    rw [hring]
    rcases hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hx
  have rslot : ∀ x, x = h ∨ x ∈ t → SlotAt st x := fun x hx => ring_slot hsi (memR x hx)
  have rgm : ∀ x, x = h ∨ x ∈ t → ∀ g ∈ st.groups, g.metaAddr ≠ x := fun x hx g hg e =>
    i23 x (memR x hx) (e ▸ List.mem_map_of_mem hg)
  have hsh := rslot h (Or.inl rfl)
  -- the written slot bytes
  have sw : ∀ a, PopW h t a → ¬ InRange (mallocCtxAddr + 0x10#64) 8 a →
      ∃ x, (x = h ∨ x ∈ t) ∧ InRange x 40 a := by
    intro a ha hn'
    rcases ha with ha | ha | ⟨ht, ha⟩ | ⟨ht, ha⟩
    · exact absurd ha hn'
    · exact ⟨h, Or.inl rfl, slot_word hsi hsh (o := 0) (n := 16) (by omega) (by rw [← add0]; exact ha)⟩
    · have hm := getD_mem (t := t) (i := 0) (len_pos ht)
      exact ⟨_, Or.inr hm, slot_word hsi (rslot _ (Or.inr hm)) (o := 0) (n := 8) (by omega)
        (by rw [← add0]; exact ha)⟩
    · have hm := getD_mem (t := t) (i := t.length - 1) (by have := len_pos ht; omega)
      exact ⟨_, Or.inr hm, slot_word hsi (rslot _ (Or.inr hm)) (o := 8) (n := 8) (by omega) ha⟩
  have hctxI : ∀ a, InRange (mallocCtxAddr + 0x10#64) 8 a → InImage a := fun a ha =>
    heapStatic_image (Or.inl (by
      simp only [InRange, mallocCtxAddr] at ha ⊢; bv_omega))
  have hctxM : ∀ a, InRange (mallocCtxAddr + 0x10#64) 8 a → CtxMut a := fun a ha => by
    unfold CtxMut; left; simp only [InRange, mallocCtxAddr] at ha ⊢; bv_omega
  let W : BitVec 64 → Prop := fun a => PopW h t a ∨ env.others a
  have hag : ∀ a, ¬ W a → Ag s₀.mem s.mem a := fun a ha =>
    ⟨(hpv a).1, (hpv a).2, hrd a (fun h' => ha (Or.inl h')) (fun h' => ha (Or.inr h'))⟩
  have regI : ∀ a, InMRegion st rs a → ¬ env.others a ∧ ¬ InImage a := fun a ha =>
    ⟨(hsep.1 a ha).2.2.1, (hsep.1 a ha).2.2.2⟩
  have hW : WOk env L st W := by
    refine ⟨fun a ha ht => ?_, fun a ha hl => ?_, fun a ha hi => ?_, fun g hg y hy hw => ?_⟩
    · have hreg := regI a (Or.inl ht)
      rcases ha with ha | ha
      · by_cases hc' : InRange (mallocCtxAddr + 0x10#64) 8 a
        · exact hreg.2 (hctxI a hc')
        · obtain ⟨x, hx, hxa⟩ := sw a ha hc'
          exact (slot_off hsi hsep habs (rslot x hx) hxa).1 ht
      · exact hreg.1 ha
    · have hl' := (hlive.2 _ hl.choose_spec.1).2 a hl.choose_spec.2
      rcases ha with ha | ha
      · by_cases hc' : InRange (mallocCtxAddr + 0x10#64) 8 a
        · exact hl'.2.2 (hctxI a hc')
        · obtain ⟨x, hx, hxa⟩ := sw a ha hc'
          exact (slot_off hsi hsep habs (rslot x hx) hxa).2.1 hl
      · exact hl'.2.1 ha
    · rcases ha with ha | ha
      · by_cases hc' : InRange (mallocCtxAddr + 0x10#64) 8 a
        · exact hctxM a hc'
        · obtain ⟨x, hx, hxa⟩ := sw a ha hc'
          exact absurd hi (slot_off hsi hsep habs (rslot x hx) hxa).2.2.2
      · exact absurd hi (env.others_offImage a ha)
    · have hgs := group_slot hsi hg
      have hga : InRange g.metaAddr 40 (g.metaAddr + BitVec.ofNat 64 y) :=
        inRange_add_q837l (by have := slot_ne0 hsi hgs; omega) hy
      rcases hw with ha | ha
      · by_cases hc' : InRange (mallocCtxAddr + 0x10#64) 8 (g.metaAddr + BitVec.ofNat 64 y)
        · exact (slot_off hsi hsep habs hgs hga).2.2.2 (hctxI _ hc')
        · obtain ⟨x, hx, hxa⟩ := sw _ ha hc'
          exact slot_sep hsi hgs (rslot x hx) (rgm x hx g hg) hga hxa
      · exact (slot_off hsi hsep habs hgs hga).2.2.1 ha
  have hpo : ∀ a, env.others a → s.mem.perm a = s₀.mem.perm a := fun a _ => (hpv a).1
  obtain ⟨kg, klive, kanon, koth, kl3, kl48⟩ :=
    keepParts hsi ⟨⟨hctx, hmas, hfree, hgroups, hav, hbrk, hbs⟩, hsep, habs, hlive, hstart, x1, x2,
      x3, x4, x5, x6, l3, l48⟩ hW hag hpo
  -- the context
  have hstat : ∀ a, HeapStatic a → ¬ CtxMut a → Ag s₀.mem s.mem a := fun a hs hm => hag a fun hw => by
    rcases hw with hw | hw
    · by_cases hc' : InRange (mallocCtxAddr + 0x10#64) 8 a
      · exact hm (hctxM a hc')
      · obtain ⟨x, hx, hxa⟩ := sw a hw hc'
        exact (slot_off hsi hsep habs (rslot x hx) hxa).2.2.2 (heapStatic_image hs)
    · exact env.others_offImage a hw (heapStatic_image hs)
  have kctx : ∀ (o n : Nat), o + n ≤ 0x3a0 → (o + n ≤ 0x10 ∨ 0x18 ≤ o) →
      ∀ i, i < n → ¬ W (mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro o n hon ho i hi hw
    have hin := ctx_word_q837l o i (by omega)
    rcases hw with hw | hw
    · by_cases hc' : InRange (mallocCtxAddr + 0x10#64) 8
          (mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
      · rw [add_ofNat_add_q837l] at hc'
        exact absurd ((ctx_in 0x10 8 (o + i) (by omega) (by omega)).1 hc') (by omega)
      · obtain ⟨x, hx, hxa⟩ := sw _ hw hc'
        exact (slot_off hsi hsep habs (rslot x hx) hxa).2.2.2 (ctx_image_q837l hin)
    · exact env.others_offImage _ hw (ctx_image_q837l hin)
  have k64 : ∀ (o : Nat) (v : BitVec 64), o + 8 ≤ 0x3a0 → (o + 8 ≤ 0x10 ∨ 0x18 ≤ o) →
      U64At s₀.mem (mallocCtxAddr + BitVec.ofNat 64 o) v →
      U64At s.mem (mallocCtxAddr + BitVec.ofNat 64 o) v := fun o v h1 h2 hu =>
    u64_keep hag (kctx o 8 h1 h2) hu
  have hctx0 := hctx
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ := hctx
  have c1' : U64At s.mem mallocCtxAddr st.secret := by
    have := k64 0 _ (by omega) (by omega) (by rw [← add0]; exact c1)
    rwa [← add0] at this
  have hctx' : CtxRep s.mem { st with freeMetaRing := t } := by
    refine ctxRep_mod (st := st) hctx0 ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩ hstat c1'
      (u32_keep hag (kctx 8 4 (by omega) (by omega)) c2)
      (u32_keep hag (kctx 0xc 4 (by omega) (by omega)) c3) hc
      (k64 0x18 _ (by omega) (by omega) c5) (k64 0x20 _ (by omega) (by omega) c6)
      (k64 0x28 _ (by omega) (by omega) c7) (k64 0x30 _ (by omega) (by omega) c8)
      (k64 0x38 _ (by omega) (by omega) c9) (k64 0x40 _ (by omega) (by omega) c10)
      (k64 0x48 _ (by omega) (by omega) c11)
      (k64 0x398 _ (by omega) (by omega) hctx0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  -- the ring words
  have notW_word : ∀ x, x ∈ t → ∀ o, (o = 0 ∨ o = 8) → (o = 0 → x ≠ t.getD 0 0#64) →
      (o = 8 → x ≠ t.getD (t.length - 1) 0#64) →
      ∀ j, j < 8 → ¬ W (x + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
    intro x hxt o ho h1 h2 j hj hw
    have hx := rslot x (Or.inr hxt)
    have hxh : x ≠ h := fun e => hht (e ▸ hxt)
    have hb := slot_ne0 hsi hx
    have ha : InRange (x + BitVec.ofNat 64 o) 8 (x + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
      inRange_add_q837l (by rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega) hj
    have h40 := slot_word hsi hx (by omega) ha
    rcases hw with (hc | hh | ⟨hne, hn0⟩ | ⟨hne, hp⟩) | ho'
    · exact (slot_off hsi hsep habs hx h40).2.2.2 (hctxI _ hc)
    · exact word_apart hsi hx hsh (o1 := o) (o2 := 0) (n1 := 8) (n2 := 16) (by omega) (by omega)
        (Or.inl hxh) ha (by rw [← add0]; exact hh)
    · have hm := getD_mem (t := t) (i := 0) (len_pos hne)
      refine word_apart hsi hx (rslot _ (Or.inr hm)) (o1 := o) (o2 := 0) (n1 := 8) (n2 := 8)
        (by omega) (by omega) ?_ ha (by rw [← add0]; exact hn0)
      rcases ho with rfl | rfl
      · exact Or.inl (h1 rfl)
      · exact Or.inr (Or.inr (by omega))
    · have hm := getD_mem (t := t) (i := t.length - 1) (by have := len_pos hne; omega)
      refine word_apart hsi hx (rslot _ (Or.inr hm)) (o1 := o) (o2 := 8) (n1 := 8) (n2 := 8)
        (by omega) (by omega) ?_ ha hp
      rcases ho with rfl | rfl
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (h2 rfl)
    · exact (slot_off hsi hsep habs hx h40).2.2.1 ho'
  have hfree' : ∀ i (hi : i < (h :: t).length), FreeMetaRep s₀.mem (h :: t) i ((h :: t)[i]) :=
    hring ▸ hfree
  have hring' : ∀ i (hi : i < t.length), FreeMetaRep s.mem t i (t[i]) := by
    intro i hi
    have hxt : t[i] ∈ t := List.getElem_mem hi
    have hne : t ≠ [] := fun e => by subst e; simp at hi
    obtain ⟨o1, o2⟩ := hfree' (i + 1) (by simp; omega)
    have g0 : t.getD 0 0#64 = t[0]'(by omega) := getD_eq (by omega)
    have gl : t.getD (t.length - 1) 0#64 = t[t.length - 1]'(by omega) := getD_eq (by omega)
    refine ⟨?_, ?_⟩
    · by_cases hi0 : i = 0
      · subst hi0
        rw [ringPrev_zero t hne, ← g0]; exact (hn hne).1
      · rw [← ringPrev_tail h t i (by omega) hi]
        refine u64_keep hag (fun j hj => ?_) o1
        have := notW_word _ hxt 0 (Or.inl rfl) (fun _ e => hi0 ?_) (fun e => by cases e) j hj
        · rwa [← add0] at this
        · rw [g0] at e; exact (List.getElem_inj htnd).1 e
    · by_cases hil : i = t.length - 1
      · have : t[i] = t.getD (t.length - 1) 0#64 := by rw [gl]; congr 1
        rw [this, show i = t.length - 1 from hil, ringNext_last t hne]
        exact (hn hne).2
      · rw [← ringNext_tail h t i (by omega)]
        exact u64_keep hag (fun j hj => notW_word _ hxt 8 (Or.inr rfl) (fun e => by cases e)
          (fun _ e => hil (by rw [gl] at e; exact (List.getElem_inj htnd).1 e)) j hj) o2
  -- the `meta_area` pages
  have hmas' : ∀ ma ∈ st.metaAreas, MetaAreaRep s.mem st.secret ma := by
    intro ma hma
    refine metaAreaRep_ag hsi hma (fun y _ => hpv _) (fun y hy => hag _ fun hw => ?_) (hmas ma hma)
    have hm := inMeta_of hsi hma (show y < 4096 by omega)
    have hreg := regI _ (Or.inr (Or.inl hm))
    rcases hw with hw | hw
    · by_cases hc' : InRange (mallocCtxAddr + 0x10#64) 8 (ma.base + BitVec.ofNat 64 y)
      · exact hreg.2 (hctxI _ hc')
      · obtain ⟨x, hx, hxa⟩ := sw _ hw hc'
        exact slot_hdr hsi (rslot x hx) hma hy hxa
    · exact hreg.1 hw
  refine ⟨⟨i1, i2, i3, i4, i5, i6, fun h0 => absurd h0 hinit, i8, i9, i10, i11, i12, i13, i14, i15,
    i16, i17, i18, htnd, fun m hm => i20 m (memR m (Or.inr hm)), i21, i22,
    fun m hm => i23 m (memR m (Or.inr hm)), i24, i25, i26, i27, i28⟩, ?_⟩
  refine ⟨⟨hctx', hmas', hring', kg, fun i hi => by rw [(hpv _).1]; exact hav i hi,
    by rw [hos]; exact hbrk, by rw [hos]; exact hbs⟩, hsep, habs, klive,
    fun h0 => absurd h0 hinit, kanon, koth, x3, fun a ha => by rw [(hpv a).1]; exact x4 a ha,
    ?_, ?_, kl3, kl48⟩
  · show 101 * st.metaAreas.length = st.groups.length + t.length + st.availMetaCount +
      (fl ++ [h]).length
    rw [hring] at x5
    simp only [List.length_cons, List.length_append, List.length_nil] at x5 ⊢
    omega
  · obtain ⟨f1, f2⟩ := x6
    have hfl : h ∉ fl := fun hm => (f2 h hm).2.1 (memR h (Or.inl rfl))
    refine ⟨List.nodup_append.2 ⟨f1, (by simp), ?_⟩, fun m hm => ?_⟩
    · intro a ha b hb e
      simp only [List.mem_singleton] at hb
      subst hb; subst e; exact hfl ha
    · rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨y1, y2, y3⟩ := f2 m hm
        exact ⟨y1, fun hmt => y2 (memR m (Or.inr hmt)), y3⟩
      · simp only [List.mem_singleton] at hm
        subst hm
        exact ⟨ring_slotOf hsi (memR _ (Or.inl rfl)), hht, i23 _ (memR _ (Or.inl rfl))⟩

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_E
/-!
# q812 `__malloc_alloc_meta` (Brief R): the current page's next slot handed out (representation)

`carveSt`: `avail_meta` moves on by 40 bytes, `avail_meta_count` drops by one, and the
`meta_area` page holding `avail_meta` has one more carved slot. `carveBody`: with the free ring
empty, the stores `ctx.avail_meta`, `ctx.avail_meta_count` and the zeroed `prev`/`next` of the new
slot give `StateInv` and `MBody` of `carveSt st` with the old `avail_meta` in flight.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag bytesAt_ag bytesAt_agO bytesAt_agO0 metaAreaRep_ag )

theorem carveMA_base (P : BitVec 64) (ma : MetaAreaDesc) : (carveMA P ma).base = ma.base := by
  unfold carveMA; split <;> rfl

theorem carveMA_next (P : BitVec 64) (ma : MetaAreaDesc) : (carveMA P ma).next = ma.next := by
  unfold carveMA; split <;> rfl

theorem carveMA_mmap (P : BitVec 64) (ma : MetaAreaDesc) : (carveMA P ma).fromMmap = ma.fromMmap := by
  unfold carveMA; split <;> rfl

theorem carveMA_ge (P : BitVec 64) (ma : MetaAreaDesc) : ma.carvedSlots ≤ (carveMA P ma).carvedSlots := by
  unfold carveMA; split
  · show ma.carvedSlots ≤ ma.carvedSlots + 1; omega
  · exact Nat.le_refl _

theorem metaAreaRep_carve {m : Memory} {sec P : BitVec 64} {ma : MetaAreaDesc}
    (h : MetaAreaRep m sec ma) : MetaAreaRep m sec (carveMA P ma) := by
  unfold carveMA; split
  · exact h
  · exact h

theorem slotOf_carve {st : MallocngState} {x : BitVec 64} (h : SlotOf st x) :
    SlotOf (carveSt st) x := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  exact ⟨carveMA (amPage st) ma, List.mem_map_of_mem hma, k,
    Nat.lt_of_lt_of_le hk (carveMA_ge _ ma), by rw [carveMA_base]⟩

theorem inMetaArea_carve {st : MallocngState} {a : BitVec 64} :
    InMetaArea (carveSt st) a ↔ InMetaArea st a := by
  constructor
  · rintro ⟨ma', hma', h⟩
    obtain ⟨ma, hma, rfl⟩ := List.mem_map.1 hma'
    exact ⟨ma, hma, by rw [carveMA_base] at h; exact h⟩
  · rintro ⟨ma, hma, h⟩
    exact ⟨_, List.mem_map_of_mem hma, by rw [carveMA_base]; exact h⟩

theorem inMRegion_carve {st : MallocngState} {rs : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InMRegion (carveSt st) rs a ↔ InMRegion st rs a := by
  unfold InMRegion
  rw [inMetaArea_carve]; rfl

theorem groupWf_tr {st st' : MallocngState} {g : GroupDesc} (hgr : st'.groups = st.groups)
    (hn1 : st'.nextGroupId = st.nextGroupId) (hn2 : st'.nextAllocId = st.nextAllocId)
    (hs : ∀ x, SlotOf st x → SlotOf st' x) (h : GroupWf st g) : GroupWf st' g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24⟩ := h
  unfold GroupWf
  rw [hgr, hn1, hn2]
  exact ⟨h1, h2, hs _ h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24⟩

theorem amNat {st : MallocngState} (hsi : StateInv st) (hc : 0 < st.availMetaCount) :
    ∃ ma0, AmNat st ma0 := by
  have hsi' := hsi
  obtain ⟨-, -, -, -, -, -, -, i8, -⟩ := hsi'
  obtain ⟨_, h2, h3, h4, ma0, hma, hb, hoff, hcnt⟩ := i8 hc
  have hm := ma_nat hsi hma
  unfold META_AREA_NSLOTS at hcnt
  refine ⟨ma0, ⟨hma, hb, hoff, hcnt, ?_, hm.1, hm.2.1, hm.2.2.1⟩⟩
  have hbN : ma0.base.toNat = st.availMeta.toNat - st.availMeta.toNat % 4096 := by
    rw [hb]; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt
    have := st.availMeta.isLt; omega
  have := Nat.mod_le st.availMeta.toNat 4096
  omega

theorem am_eq {st : MallocngState} {ma0 : MetaAreaDesc} (A : AmNat st ma0) :
    st.availMeta = ma0.base + BitVec.ofNat 64 (24 + 40 * ma0.carvedSlots) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat_q837l _ _ (by have := A.hi; have := A.cnt; omega), A.eq]; omega

theorem am_slotAt {st : MallocngState} {ma0 : MetaAreaDesc} (A : AmNat st ma0)
    (hc : 0 < st.availMetaCount) : SlotAt st st.availMeta :=
  ⟨ma0, A.mem, ma0.carvedSlots, by have := A.cnt; omega, am_eq A⟩

theorem am_not_slotOf {st : MallocngState} (hsi : StateInv st) {ma0 : MetaAreaDesc}
    (A : AmNat st ma0) : ¬ SlotOf st st.availMeta := by
  rintro ⟨ma, hma, k, hk, e⟩
  have hm := ma_nat hsi hma
  have e' : st.availMeta.toNat = ma.base.toNat + 24 + 40 * k := by
    rw [e, toNat_add_ofNat_q837l _ _ (by omega)]; omega
  have hcnt := A.cnt; have := A.eq; have := A.al
  have hbase : ma.base.toNat = ma0.base.toNat := by
    by_cases hb : ma.base.toNat = ma0.base.toNat
    · exact hb
    · have := pages_apart hm.1 A.al hb; omega
  have hmeq : ma = ma0 := by
    have hnd := (show StateInv st from hsi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1 : ma.base = ma0.base := BitVec.eq_of_toNat_eq hbase
    exact nodup_map_inj hnd hma A.mem h1
  subst hmeq
  omega

theorem am_ne_slotOf {st : MallocngState} (hsi : StateInv st) {ma0 : MetaAreaDesc}
    (A : AmNat st ma0) {x : BitVec 64} (hx : SlotOf st x) : x ≠ st.availMeta := fun e =>
  am_not_slotOf hsi A (e ▸ hx)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_F
/-!
# q812 `__malloc_alloc_meta` (Brief R): carving the current page (representation)

`wokGen`: writes to context words, to slots that are not groups' `meta`s and to `others` are
`WOk`. `ctx_notW`: context words off the written ones. `carveBody`: the carve step.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag bytesAt_ag bytesAt_agO bytesAt_agO0 metaAreaRep_ag )

theorem wokGen {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {s₀ : State} (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L)
    (hlive : HeapLive env L s₀) {W : BitVec 64 → Prop} (X : BitVec 64 → Prop)
    (hX : ∀ x, X x → SlotAt st x) (hXg : ∀ x, X x → ∀ g ∈ st.groups, g.metaAddr ≠ x)
    (hW : ∀ a, W a → CtxMut a ∨ (∃ x, X x ∧ InRange x 40 a) ∨ env.others a) :
    WOk env L st W := by
  have regI : ∀ a, InMRegion st rs a → ¬ env.others a ∧ ¬ InImage a := fun a ha =>
    ⟨(hsep.1 a ha).2.2.1, (hsep.1 a ha).2.2.2⟩
  have hcI : ∀ a, CtxMut a → InImage a := fun a h => heapStatic_image (ctxMut_static h)
  refine ⟨fun a ha ht => ?_, fun a ha hl => ?_, fun a ha hi => ?_, fun g hg y hy hw => ?_⟩
  · have hreg := regI a (Or.inl ht)
    rcases hW a ha with h | ⟨x, hx, hxa⟩ | h
    · exact hreg.2 (hcI a h)
    · exact (slot_off hsi hsep habs (hX x hx) hxa).1 ht
    · exact hreg.1 h
  · have hl' := (hlive.2 _ hl.choose_spec.1).2 a hl.choose_spec.2
    rcases hW a ha with h | ⟨x, hx, hxa⟩ | h
    · exact hl'.2.2 (hcI a h)
    · exact (slot_off hsi hsep habs (hX x hx) hxa).2.1 hl
    · exact hl'.2.1 h
  · rcases hW a ha with h | ⟨x, hx, hxa⟩ | h
    · exact h
    · exact absurd hi (slot_off hsi hsep habs (hX x hx) hxa).2.2.2
    · exact absurd hi (env.others_offImage a h)
  · have hgs := group_slot hsi hg
    have hga : InRange g.metaAddr 40 (g.metaAddr + BitVec.ofNat 64 y) :=
      inRange_add_q837l (by have := slot_ne0 hsi hgs; omega) hy
    rcases hW _ hw with h | ⟨x, hx, hxa⟩ | h
    · exact (slot_off hsi hsep habs hgs hga).2.2.2 (hcI _ h)
    · exact slot_sep hsi hgs (hX x hx) (hXg x hx g hg) hga hxa
    · exact (slot_off hsi hsep habs hgs hga).2.2.1 h

theorem ctx_notW {W : BitVec 64 → Prop} {c0 n0 : Nat}
    (hW : ∀ a, W a → InRange (mallocCtxAddr + BitVec.ofNat 64 c0) n0 a ∨ ¬ InImage a)
    (hc0 : c0 + n0 ≤ 0x3a0) (o i : Nat) (hoi : o + i < 0x3a0) (hd : o + i < c0 ∨ c0 + n0 ≤ o + i) :
    ¬ W (mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro hw
  rcases hW _ hw with h | h
  · rw [add_ofNat_add_q837l] at h
    have := (ctx_in c0 n0 (o + i) hc0 hoi).1 h
    omega
  · exact h (ctx_image_q837l (ctx_word_q837l o i hoi))

/-- Context words off `[c0, c0 + n0)` are kept. -/
theorem ctx_keep64 {m m' : Memory} {W : BitVec 64 → Prop} (hag : ∀ a, ¬ W a → Ag m m' a)
    {c0 n0 : Nat} (hW : ∀ a, W a → InRange (mallocCtxAddr + BitVec.ofNat 64 c0) n0 a ∨ ¬ InImage a)
    (hc0 : c0 + n0 ≤ 0x3a0) (o : Nat) (ho : o + 8 ≤ 0x3a0) (hd : o + 8 ≤ c0 ∨ c0 + n0 ≤ o)
    {v : BitVec 64} (h : U64At m (mallocCtxAddr + BitVec.ofNat 64 o) v) :
    U64At m' (mallocCtxAddr + BitVec.ofNat 64 o) v :=
  u64_keep hag (fun i hi => ctx_notW hW hc0 o i (by omega) (by omega)) h

theorem ctx_keep32 {m m' : Memory} {W : BitVec 64 → Prop} (hag : ∀ a, ¬ W a → Ag m m' a)
    {c0 n0 : Nat} (hW : ∀ a, W a → InRange (mallocCtxAddr + BitVec.ofNat 64 c0) n0 a ∨ ¬ InImage a)
    (hc0 : c0 + n0 ≤ 0x3a0) (o : Nat) (ho : o + 4 ≤ 0x3a0) (hd : o + 4 ≤ c0 ∨ c0 + n0 ≤ o)
    {v : BitVec 32} (h : U32At m (mallocCtxAddr + BitVec.ofNat 64 o) v) :
    U32At m' (mallocCtxAddr + BitVec.ofNat 64 o) v :=
  u32_keep hag (fun i hi => ctx_notW hW hc0 o i (by omega) (by omega)) h

theorem ctx_static_keep {m m' : Memory} {W : BitVec 64 → Prop} (hag : ∀ a, ¬ W a → Ag m m' a)
    (hW : ∀ a, W a → CtxMut a ∨ ¬ InImage a) :
    ∀ a, HeapStatic a → ¬ CtxMut a → Ag m m' a := fun a hs hm => hag a fun hw => by
  rcases hW a hw with h | h
  · exact hm h
  · exact h (heapStatic_image hs)

theorem ctx0 (v : BitVec 64) {m : Memory}
    (h : U64At m (mallocCtxAddr + BitVec.ofNat 64 0) v) : U64At m mallocCtxAddr v := by
  rwa [← add0] at h

theorem ctx0' {v : BitVec 64} {m : Memory}
    (h : U64At m mallocCtxAddr v) : U64At m (mallocCtxAddr + BitVec.ofNat 64 0) v := by
  rwa [← add0]

theorem filter_carve (P : BitVec 64) : ∀ l : List MetaAreaDesc,
    ((l.map (carveMA P)).filter MetaAreaDesc.fromMmap).length =
      (l.filter MetaAreaDesc.fromMmap).length
  | [] => rfl
  | ma :: l => by
    simp only [List.map_cons, List.filter_cons, carveMA_mmap]
    split <;> simp [filter_carve P l]

theorem cs_am (st : MallocngState) : (carveSt st).availMeta = st.availMeta + BitVec.ofNat 64 40 :=
  rfl
theorem cs_cnt (st : MallocngState) : (carveSt st).availMetaCount = st.availMetaCount - 1 := rfl
theorem cs_ring (st : MallocngState) : (carveSt st).freeMetaRing = st.freeMetaRing := rfl
theorem cs_ma (st : MallocngState) :
    (carveSt st).metaAreas = st.metaAreas.map (carveMA (amPage st)) := rfl

theorem carveBody {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s₀ s : State}
    (hsi : StateInv st) (hb : MBody env L st rs fl s₀) (hring : st.freeMetaRing = [])
    (hc : 0 < st.availMetaCount) (hos : s.os = s₀.os)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hrd : ∀ a, ¬ CarveW st.availMeta a → ¬ env.others a → s.mem.read8 a = s₀.mem.read8 a)
    (f18 : U64At s.mem (mallocCtxAddr + 0x18#64) (st.availMeta + BitVec.ofNat 64 40))
    (f20 : U64At s.mem (mallocCtxAddr + 0x20#64) (BitVec.ofNat 64 (st.availMetaCount - 1))) :
    StateInv (carveSt st) ∧ MBody env L (carveSt st) rs (fl ++ [st.availMeta]) s := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, x1, x2, x3, x4, x5, x6, l3, l48⟩ := hb
  have hb0 : MBody env L st rs fl s₀ :=
    ⟨hrep, hsep, habs, hlive, hstart, x1, x2, x3, x4, x5, x6, l3, l48⟩
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hbrk, hbs⟩ := hrep
  obtain ⟨ma0, A⟩ := amNat hsi hc
  have hamS := am_slotAt A hc
  have hsi0 := hsi
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi0
  have hinit : st.initDone ≠ 0 := fun h0 => by rw [(i7 h0).2.1] at hc; exact Nat.lt_irrefl _ hc
  have hamg : ∀ g ∈ st.groups, g.metaAddr ≠ st.availMeta := fun g hg =>
    am_ne_slotOf hsi A (group_slotOf hsi hg)
  let W : BitVec 64 → Prop := fun a => CarveW st.availMeta a ∨ env.others a
  have hag : ∀ a, ¬ W a → Ag s₀.mem s.mem a := fun a ha =>
    ⟨(hpv a).1, (hpv a).2, hrd a (fun h' => ha (Or.inl h')) (fun h' => ha (Or.inr h'))⟩
  have hamb := slot_ne0 hsi hamS
  have hW3 : ∀ a, W a → CtxMut a ∨ (∃ x, x = st.availMeta ∧ InRange x 40 a) ∨ env.others a := by
    intro a ha
    rcases ha with (h | h) | h
    · left; unfold CtxMut; left
      have e : (mallocCtxAddr + 0x18#64 : BitVec 64).toNat = 0x1011218 + 0x18 := rfl
      have e' : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
      unfold InRange at h ⊢; rw [e] at h; rw [e']; omega
    · right; left; exact ⟨_, rfl, by unfold InRange at h ⊢; omega⟩
    · right; right; exact h
  have hWok : WOk env L st W := wokGen hsi hsep habs hlive (fun x => x = st.availMeta)
    (fun x hx => hx ▸ hamS) (fun x hx g hg => hx ▸ hamg g hg) hW3
  have hpo : ∀ a, env.others a → s.mem.perm a = s₀.mem.perm a := fun a _ => (hpv a).1
  obtain ⟨kg, klive, kanon, koth, kl3, kl48⟩ := keepParts hsi hb0 hWok hag hpo
  have hWc : ∀ a, W a → InRange (mallocCtxAddr + BitVec.ofNat 64 0x18) 16 a ∨ ¬ InImage a := by
    intro a ha
    rcases ha with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (slot_off hsi hsep habs hamS (by unfold InRange at h ⊢; omega)).2.2.2
    · exact Or.inr (env.others_offImage a h)
  have hctx0 := hctx
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ := hctx
  have hctx' : CtxRep s.mem (carveSt st) := by
    refine ctxRep_mod (st := st) hctx0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (ctx_static_keep hag (fun a ha => by
        rcases hW3 a ha with h | ⟨x, hx, hxa⟩ | h
        · exact Or.inl h
        · subst hx; exact Or.inr (slot_off hsi hsep habs hamS hxa).2.2.2
        · exact Or.inr (env.others_offImage a h)))
      (ctx0 _ (ctx_keep64 hag hWc (by omega) 0 (by omega) (by omega) (ctx0' c1)))
      (ctx_keep32 hag hWc (by omega) 8 (by omega) (by omega) c2)
      (ctx_keep32 hag hWc (by omega) 0xc (by omega) (by omega) c3)
      (ctx_keep64 hag hWc (by omega) 0x10 (by omega) (by omega) c4) f18 f20
      (ctx_keep64 hag hWc (by omega) 0x28 (by omega) (by omega) c7)
      (ctx_keep64 hag hWc (by omega) 0x30 (by omega) (by omega) c8)
      (ctx_keep64 hag hWc (by omega) 0x38 (by omega) (by omega) c9)
      (ctx_keep64 hag hWc (by omega) 0x40 (by omega) (by omega) c10)
      (ctx_keep64 hag hWc (by omega) 0x48 (by omega) (by omega) c11)
      (ctx_keep64 hag hWc (by omega) 0x398 (by omega) (by omega)
        hctx0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have regI : ∀ a, InMRegion st rs a → ¬ env.others a ∧ ¬ InImage a := fun a ha =>
    ⟨(hsep.1 a ha).2.2.1, (hsep.1 a ha).2.2.2⟩
  have hmas' : ∀ ma ∈ (carveSt st).metaAreas, MetaAreaRep s.mem (carveSt st).secret ma := by
    intro ma' hma'
    obtain ⟨ma, hma, rfl⟩ := List.mem_map.1 hma'
    refine metaAreaRep_carve (metaAreaRep_ag hsi hma (fun y _ => hpv _)
      (fun y hy => hag _ fun hw => ?_) (hmas ma hma))
    have hm := inMeta_of hsi hma (show y < 4096 by omega)
    have hreg := regI _ (Or.inr (Or.inl hm))
    rcases hW3 _ hw with h | ⟨x, hx, hxa⟩ | h
    · exact hreg.2 (heapStatic_image (ctxMut_static h))
    · subst hx; exact slot_hdr hsi hamS hma hy hxa
    · exact hreg.1 h
  -- the pure state
  have hq := Nat.div_add_mod ma0.base.toNat 4096
  have hAeq := A.eq; have hAc := A.cnt; have hAal := A.al; have hAhi := A.hi
  have hsi' : StateInv (carveSt st) := by
    refine ⟨i1, by unfold META_AREA_NSLOTS at i2 ⊢; show st.availMetaCount - 1 ≤ 101; omega,
      i3, i4, i5, i6, fun h0 => absurd h0 hinit, fun hc1 => ?_, i9, i10, i11, ?_, ?_, i14, ?_, ?_,
      ?_, ?_, i19, fun m hm => absurd hm (by rw [cs_ring, hring]; simp), i21, i22,
      fun m hm => absurd hm (by rw [cs_ring, hring]; simp),
      fun g hg => groupWf_tr (st := st) (st' := carveSt st) rfl rfl rfl (fun x hx => slotOf_carve hx)
        (i24 g hg), i25, i26, i27,
      ?_⟩
    · -- the new `avail_meta`
      have hc1' : 0 < st.availMetaCount - 1 := hc1
      have e40 : (st.availMeta + BitVec.ofNat 64 40).toNat = st.availMeta.toNat + 40 :=
        toNat_add_ofNat_q837l _ _ (by omega)
      rw [cs_am, cs_cnt]
      rw [cs_cnt] at hc1
      have hmod : (st.availMeta.toNat + 40) % 4096 = 24 + 40 * (ma0.carvedSlots + 1) := by omega
      have h8 : (st.availMeta.toNat + 40) % 8 = 0 := by omega
      have hpg : st.availMeta.toNat + 40 - (st.availMeta.toNat + 40) % 4096 = ma0.base.toNat := by
        omega
      refine ⟨fun e => by rw [e] at e40; simp at e40, by rw [e40]; exact h8,
        by rw [e40, hmod]; omega, by rw [e40, hmod]; omega,
        carveMA (amPage st) ma0, by rw [cs_ma]; exact List.mem_map_of_mem A.mem, ?_, ?_, ?_⟩
      · rw [carveMA_base, e40, hpg, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · unfold carveMA; rw [if_pos A.base]; show 24 + 40 * (ma0.carvedSlots + 1) = _
        rw [e40, hmod]
      · unfold carveMA; rw [if_pos A.base]; show ma0.carvedSlots + 1 + (st.availMetaCount - 1) = _
        unfold META_AREA_NSLOTS; omega
    · show st.brkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.map _).length
      rw [List.length_map]; exact i12
    · intro h0
      obtain ⟨y1, y2, y3⟩ := i13 h0
      exact ⟨by show st.metaAreas.map _ = []; rw [y1]; rfl, y2, y3⟩
    · show st.metaAreas.map _ = [] ↔ _
      rw [List.map_eq_nil_iff]; exact i15
    · intro ma' hl
      have hl' : (st.metaAreas.map (carveMA (amPage st))).getLast? = some ma' := hl
      rw [List.getLast?_map] at hl'
      obtain ⟨ma, hma, rfl⟩ := Option.map_eq_some_iff.1 hl'
      rw [carveMA_base, carveMA_next]; exact i16 ma hma
    · show ((st.metaAreas.map (carveMA (amPage st))).map MetaAreaDesc.base).Nodup
      rw [List.map_map]
      have : (MetaAreaDesc.base ∘ carveMA (amPage st)) = MetaAreaDesc.base :=
        funext fun ma => carveMA_base _ ma
      rw [this]; exact i17
    · intro ma' hma'
      obtain ⟨ma, hma, rfl⟩ := List.mem_map.1 hma'
      obtain ⟨y1, y2, y3, y4, y5⟩ := i18 ma hma
      rw [carveMA_base]
      refine ⟨y1, y2, y3, y4, ?_⟩
      unfold carveMA; split
      · rename_i hbe
        have : ma = ma0 := nodup_map_inj i17 hma A.mem (hbe.trans A.base.symm)
        subst this
        show ma.carvedSlots + 1 ≤ META_AREA_NSLOTS
        unfold META_AREA_NSLOTS; omega
      · exact y5
    · obtain ⟨j1, j2, j3, j4⟩ := i28
      refine ⟨fun hs => ?_, j2, j3, j4⟩
      show _ ≤ ((st.metaAreas.map (carveMA (amPage st))).filter MetaAreaDesc.fromMmap).length + _
      rw [filter_carve]; exact j1 hs
  refine ⟨hsi', ⟨hctx', hmas', fun i hi => absurd hi (by
      show ¬ i < st.freeMetaRing.length; rw [hring]; simp), kg,
    fun i hi => by rw [(hpv _).1]; exact hav i hi, by rw [hos]; exact hbrk, by rw [hos]; exact hbs⟩,
    ?_, habs, klive, fun h0 => absurd h0 hinit, kanon, koth, x3,
    fun a ha => by rw [(hpv a).1]; exact x4 a ha, ?_, ?_, kl3, kl48⟩
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hsep
    exact ⟨fun a ha => m1 a (inMRegion_carve.1 ha), m2, m3, m4, m5,
      fun a ha => m6 a (inMetaArea_carve.1 ha), m7, m8⟩
  · show 101 * (st.metaAreas.map _).length = st.groups.length + st.freeMetaRing.length +
      (st.availMetaCount - 1) + (fl ++ [st.availMeta]).length
    rw [List.length_map, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega
  · obtain ⟨f1, f2⟩ := x6
    have hfl : st.availMeta ∉ fl := fun hm => am_not_slotOf hsi A (f2 _ hm).1
    refine ⟨List.nodup_append.2 ⟨f1, by simp, ?_⟩, fun m hm => ?_⟩
    · intro a ha b hb e
      simp only [List.mem_singleton] at hb
      subst hb; subst e; exact hfl ha
    · rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨y1, y2, y3⟩ := f2 m hm
        exact ⟨slotOf_carve y1, y2, y3⟩
      · simp only [List.mem_singleton] at hm
        subst hm
        refine ⟨⟨carveMA (amPage st) ma0, List.mem_map_of_mem A.mem, ma0.carvedSlots, ?_, ?_⟩,
          by show _ ∉ st.freeMetaRing; rw [hring]; simp,
          fun hm => hamg _ (List.mem_map.1 hm).choose_spec.1 (List.mem_map.1 hm).choose_spec.2⟩
        · unfold carveMA; rw [if_pos A.base]; show ma0.carvedSlots < ma0.carvedSlots + 1; omega
        · rw [carveMA_base]; exact am_eq A

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_G
/-!
# q812 `__malloc_alloc_meta` (Brief R): the prologue, `0x100bb2c`–`0x100bb44`

`stp x29, x30, [sp, #-0x50]!; mov x29, sp; stp x19, x20, [sp, #0x10]; adrp x20, ctx; add x0,
x20, #0x218; ldr w0, [x0, #8]; cbz w0` — the frame, then `init_done` read: on to `0x100bb48`
(initialized) or `0x100bb88` (the first call's initialization). Also a pair store through a
general register (`sStpG`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag gM0 stpPre0 sLd sBc sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## A pair store through a register -/

theorem x_stpG (u : State) (rt1 rt2 : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hal : checkAddrSPAligned u addr = true) (hea : evalAddrMode u addr = (ea, none))
    (hw1 : Q772.RwN u.mem ea 8) (hw2 : Q772.RwN u.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 rt1 rt2 addr) u =
      { u with
        mem := (u.mem.write64 ea (u.readReg64 rt1)).write64 (ea + 8#64) (u.readReg64 rt2)
        pc := u.pc + 4#64 } := by
  simp only [execInstPure, execStp, hal, hea, MemWidth.bytes, Q772.canWrite_rw hw1,
    Q772.canWrite_rw hw2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.writeSized, CpuState.setMem, CpuState.advancePC]

theorem e_stpG (u u' : State) (rt1 rt2 : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hd : u.dit = true) (hal : checkAddrSPAligned u addr = true) (hea : (evalAddrMode u addr).1 = ea)
    (hw1 : Q772.RwN u.mem ea 8) (hw2 : Q772.RwN u.mem (ea + 8#64) 8) :
    instEffects u u' (.stp .W64 rt1 rt2 addr) = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase, hal, hea, pairMemWidth,
    MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self]

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- `stp rt1, rt2, [addr]` of `x1 b`, `x2 b` at `ea`. -/
theorem sStpG (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (rt1 rt2 : Reg)
    (addr : AddrMode) (ea : BitVec 64) (x1 x2 : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 rt1 rt2 addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw1 : ∀ b, Q772.RwN (m b) ea 8) (hw2 : ∀ b, Q772.RwN (m b) (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 rt1 = x1 b) (hv2 : ∀ b, (S b).readReg64 rt2 = x2 b)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP (((m b).write64 ea (x1 b)).write64 (ea + 8#64) (x2 b))
        (v b) (ps b) (O b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have r1 : ∀ b, Q772.RwN (S b).mem ea 8 := fun b => by rw [(hS b).mem]; exact hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem (ea + 8#64) 8 := fun b => by rw [(hS b).mem]; exact hw2 b
  refine stM hS hlt o _ (X + 4#64) SP (fun b => ((m b).write64 ea (x1 b)).write64 (ea + 8#64) (x2 b))
    [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec (fun b => ?_) (fun b => ?_)
    (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv (fun e => by cases e)
  · rw [x_stpG (S b) rt1 rt2 addr ea (hal _) (hea b) (r1 b) (r2 b), hv1 b, hv2 b, (hS b).mem,
      (hS b).pc, ← (hS b).sp]
  · exact e_stpG _ _ rt1 rt2 addr ea (hS b).dit (hal _) (by rw [hea b]) (r1 b) (r2 b)
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

end

/-! ## The frame -/

theorem win50 {SP : BitVec 64} {m : Memory} (hB : 0x50 ≤ SP.toNat)
    (hW : ∀ a, Win SP 0x50 a → IsRw m a) (o : Nat) (ho : o + 8 ≤ 0x50) :
    Q772.RwN m (fB SP + BitVec.ofNat 64 o) 8 :=
  win_rw hW (o := o) (by rw [toNat_addc _ o (by rw [fB_nat_q837l hB]; have := SP.isLt; omega), fB_nat_q837l hB])
    ho hB

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem AC.win (c : AC env p s) (b : Bool) {a : BitVec 64} (h : Win (s false).sp 0x50 a) :
    stackBelow p.stackLo (s b).sp a := by
  have h1 := (c.stk_q837l false).1; unfold allocMetaStack at h1
  unfold Win at h; unfold stackBelow; rw [c.sp b]; omega

theorem AC.winRw (c : AC env p s) (b : Bool) {a : BitVec 64} (h : Win (s false).sp 0x50 a) :
    IsRw (s b).mem a := ((c.stk_q837l b).2.2 a (c.win b h)).1

theorem AC.winOth (c : AC env p s) (b : Bool) {a : BitVec 64} (h : Win (s false).sp 0x50 a) :
    env.others a := (c.sec b).2.2 a (c.win b h)

theorem AC.code (c : AC env p s) (b : Bool) : Q772.Code (s b).mem := by
  have := (c.ld b)
  exact Q772.code_of_loaded this

theorem AC.initD (c : AC env p s) : p.st.initDone = 0 ∨ p.st.initDone = 1 := by
  have := c.si_q837l.1; omega

/-- The prologue and the `init_done` test. -/
theorem proRun {k : State → State} {Q : (Bool → State) → Prop} (c : AC env p s)
    (H1 : p.st.initDone = 1 → ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bb48#64
      (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (fR (s b) (fB (s false).sp) 1#64) none (s b).os) → TR k s T Q)
    (H0 : p.st.initDone = 0 → ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bb88#64
      (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (fR (s b) (fB (s false).sp) 0#64) none (s b).os) → TR k s T Q) :
    TR k s s Q := by
  have h80 := c.sp80_q837l
  have hal := c.al false
  generalize hSP : (s false).sp = SP at H1 H0 h80 hal
  have hsp : ∀ b, (s b).sp = SP := fun b => (c.sp b).trans hSP
  have hS : ∀ b, SV (s b) (s b) 0x100bb2c#64 SP (s b).mem (fun j => (s b).regs.read j) none
      (s b).os := fun b => by
    have := sv_entry (s b) (c.code b) (c.run b) (c.dit b)
    rw [c.pc b, hsp b] at this; exact this
  have hle : ∀ b, SP.toNat ≤ (s b).sp.toNat := fun b => by rw [hsp b]; exact Nat.le_refl _
  have hW : ∀ b a, Win SP 0x50 a → IsRw (s b).mem a := fun b a h => c.winRw b (by rw [hSP]; exact h)
  have hw0 := fun b => win50 h80 (hW b) 0 (by omega)
  have hw8 := fun b => win50 h80 (hW b) 8 (by omega)
  refine stpPre0 hS hle (fun b => c.ra_ne b _ (by decide) (by decide)) hal 0xab2c
    0xffffffffffffffb0#64 0x100bb30#64 rfl (fun b => by simpa [fB] using hw0 b)
    (fun b => by simpa [fB, BitVec.add_assoc] using hw8 b) (fun T hT => ?_)
  have hlt : ∀ b, (fB SP).toNat < (s b).sp.toNat := fun b => by rw [hsp b, fB_nat_q837l h80]; omega
  have hal' : (fB SP).toNat % 16 = 0 := by rw [fB_nat_q837l h80]; omega
  refine stR_q837l hT hlt 0xab30 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100bb34#64 29
    (fun _ => fB SP) rfl
    (fun b => by rw [Q812W2.x_movsp]; simp [(hT b).sp, (hT b).pc, fB]) (fun T hT' => ?_)
  clear hT
  have r16 := fun b => win50 h80 (hW b) 0x10 (by omega)
  have r24 := fun b => win50 h80 (hW b) 0x18 (by omega)
  refine stStp hT' hlt hal' 0xab34 19 20 0x10#64 0x100bb38#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (by simpa [fB] using r16 b)))
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (by
      simpa [fB, BitVec.add_assoc] using r24 b)))
    (fun T hT => ?_)
  clear hT'
  have hT0 : ∀ b, SV (s b) (T b) 0x100bb38#64 (fB SP) (fM (s b) (fB SP))
      (upd (fun j => (s b).regs.read j) 29#5 (fB SP)) none (s b).os := fun b =>
    (hT b).cast_q837l rfl rfl (by unfold fM fB; simp [upd]) (fun _ => rfl)
  clear hT
  refine stR_q837l hT0 hlt 0xab38 (.adr true (.gpr 20#5) 0x6000#64) 0x100bb3c#64 20
    (fun _ => 0x1011000#64) rfl
    (fun b => by
      rw [x_adrp _ _ _ rfl, (hT0 b).pc,
        show (0x100bb38#64 &&& 0xfffffffffffff000#64) + 0x6000#64 = 0x1011000#64 by decide]
      rfl) (fun T hT' => ?_)
  clear hT0
  refine stR_q837l hT' hlt 0xab3c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 0x218#12 false)
    0x100bb40#64 0 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT' b).regs, (hT' b).pc]; simp) (fun T hT => ?_)
  clear hT'
  -- the frame only writes the window
  have hWr : ∀ b, Q772.Wrote (Win SP 0x50) (s b).mem (fM (s b) (fB SP)) := fun b => by
    have st := fun o ho => win50_set_q837l (SP := SP) h80 o ho
    have r := fun o ho => win50 (SP := SP) h80 (hW b) o ho
    have e18 : fB SP + 0x10#64 + 8#64 = fB SP + BitVec.ofNat 64 0x18 := by bv_omega
    have w1 := Q772.Wrote.w64_q837l ((s b).regs.read 29) (by simpa using st 0 (by omega))
      (by simpa using r 0 (by omega))
    have w2 := w1.trans_q837l (Q772.Wrote.w64_q837l ((s b).regs.read 30) (st 8 (by omega))
      (w1.rwN (r 8 (by omega))))
    have w3 := w2.trans_q837l (Q772.Wrote.w64_q837l ((s b).regs.read 19) (st 0x10 (by omega))
      (w2.rwN (r 0x10 (by omega))))
    have w4 := w3.trans_q837l (Q772.Wrote.w64_q837l (a := fB SP + 0x10#64 + 8#64) ((s b).regs.read 20)
      (by rw [e18]; exact st 0x18 (by omega)) (by rw [e18]; exact w3.rwN (r 0x18 (by omega))))
    exact w4
  have hnI : ∀ a, Win SP 0x50 a → ¬ InImage a := fun a h =>
    ((c.stk_q837l false).2.2 a (c.win false (by rw [hSP]; exact h))).2
  have hid : ∀ b, U32At (fM (s b) (fB SP)) (mallocCtxAddr + 0x08#64)
      (BitVec.ofNat 32 p.st.initDone) := fun b =>
    bytesAt_wrote (hWr b) (fun i hi hw => hnI _ hw (ctx_image_q837l (by
      have := ctx_word_q837l 8 i (by rw [len_leBytes32_q837l] at hi; omega)
      simpa using this))) ((c.mb_q837l b).1.1.2.1)
  refine sLd hT hlt 0xab40 .W32 .W32 0 (.Offset (.gpr 0#5) 8#64) (mallocCtxAddr + 0x08#64)
    (fun _ => BitVec.setWidth 64 (BitVec.ofNat 32 p.st.initDone)) rfl
    (fun b => by simp [(hT b).regs, mallocCtxAddr]) (fun b => (Q812C.u32_read (hid b)).2)
    (fun b => by simp [(Q812C.u32_read (hid b)).1]) (fun T hT' => ?_)
  clear hT
  rcases c.initD with h0 | h1
  · refine stJ_q837l hT' hlt 0xab44 (.cbz .W32 false (.gpr 0#5) 0x44#64) 0x100bb88#64 rfl
      (fun b => by simp [(hT' b).regs, (hT' b).pc, h0]) (fun T hT => ?_)
    refine H0 h0 T (fun b => ((hT b).cast_q837l rfl rfl rfl (fun j => ?_)).weak)
    unfold fR; simp only [upd, h0]
    split <;> simp_all
  · refine stJ_q837l hT' hlt 0xab44 (.cbz .W32 false (.gpr 0#5) 0x44#64) 0x100bb48#64 rfl
      (fun b => by simp [(hT' b).regs, (hT' b).pc, h1]) (fun T hT => ?_)
    refine H1 h1 T (fun b => ((hT b).cast_q837l rfl rfl rfl (fun j => ?_)).weak)
    unfold fR; simp only [upd, h1]
    split <;> simp_all

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_H
/-!
# q812 `__malloc_alloc_meta` (Brief R): the return, `0x100bda4`–`0x100bdb4`, and the stop of a
path without system calls

* `retRun`: `stp xzr, xzr, [x19]; mov x0, x19; ldp x19, x20, [sp, #0x10];
  ldp x29, x30, [sp], #0x50; ret`;
* `finNS`: `QA` at the return of a path that only wrote the frame and bytes `HW` of the
  allocator's footprint, with no system call.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag gM0 stpPre0 sLd sBc sSt_q837l ML)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## Memory helpers -/

theorem ML.w64 {A : BitVec 64 → Prop} {m₁ m₂ : Memory} (h : ML A m₁ m₂) (x v : BitVec 64) :
    ML A (m₁.write64 x v) (m₂.write64 x v) := by
  unfold Mem.write64
  exact (((((((h.w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _

/-- A word kept by a write of a word apart from it. -/
theorem u64_wa {m : Memory} {a x v : BitVec 64} (w : BitVec 64) (ha : Q772.RwN m a 8)
    (hof : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ i, i < 8 → ¬ InRange a 8 (x + BitVec.ofNat 64 i))
    (h : U64At m x v) : U64At (m.write64 a w) x v :=
  bytesAt_wrote (Q772.Wrote.w64_q837l (A := InRange a 8) w (fun i hi => inRange_add_q837l hof hi) ha)
    (fun i hi => hd i (by rw [len_leBytes64_q837l] at hi; exact hi)) h

/-! ## The return -/

/-- `0x100bda4`–`0x100bdb4`: the zeroed `prev`/`next` of the slot `A = x19`, the restores and the
return to `Y`. -/
theorem retRun {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B SP Y A : BitVec 64} {m : Bool → Memory} {u : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) 0x100bda4#64 B (m b) (u b) (ps b) (O b))
    (hB : B + 0x50#64 = SP) (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hsp : ∀ b, (s b).sp = SP)
    (hal : B.toNat % 16 = 0) (hra : ∀ b, 0x100bdb4#64 ≠ (s b).regs.read 30)
    (hA : ∀ b, u b 19#5 = A) (hwA : ∀ b, Q772.RwN (m b) A 8) (hwA8 : ∀ b, Q772.RwN (m b) (A + 8#64) 8)
    (hr : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (hY : ∀ b, (((m b).write64 A 0#64).write64 (A + 8#64) 0#64).read64 (B + 8#64) = Y)
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (((m b).write64 A 0#64).write64 (A + 8#64) 0#64)
      (upd (upd (upd (upd (upd (u b) 0#5 A) 19#5
        ((((m b).write64 A 0#64).write64 (A + 8#64) 0#64).read64 (B + 0x10#64))) 20#5
        ((((m b).write64 A 0#64).write64 (A + 8#64) 0#64).read64 (B + 0x10#64 + 8#64))) 29#5
        ((((m b).write64 A 0#64).write64 (A + 8#64) 0#64).read64 B)) 30#5 Y) none (O b)) →
      TR k s T Q) :
    TR k s S Q := by
  refine sStpG hS hlt 0xada4 .xzr .xzr (.Offset (.gpr 19#5) 0#64) A (fun _ => 0#64) (fun _ => 0#64)
    rfl (fun b => by simp [(hS b).regs, hA b]) hwA hwA8 (fun b => by simp) (fun b => by simp)
    (fun T hT => ?_)
  have hT' : ∀ b, SV (E b) (T b) 0x100bda8#64 B (((m b).write64 A 0#64).write64 (A + 8#64) 0#64)
      (u b) (ps b) (O b) := fun b => (hT b).cast_q837l rfl rfl rfl (fun _ => rfl)
  clear hT
  refine stR_q837l hT' hlt 0xada8 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0)
    0x100bdac#64 0 (fun _ => A) rfl (fun b => by simp [(hT' b).regs, (hT' b).pc, hA b])
    (fun T hT => ?_)
  clear hT'
  have hr' : ∀ b o, o + 8 ≤ 0x50 →
      Q772.RwN (((m b).write64 A 0#64).write64 (A + 8#64) 0#64) (B + BitVec.ofNat 64 o) 8 :=
    fun b o ho => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (hr b o ho))
  have e18 : B + 0x10#64 + 8#64 = B + BitVec.ofNat 64 0x18 := by bv_omega
  refine stLdp hT hlt hal 0xadac 19 20 0x10#64 0x100bdb0#64 rfl (fun b => hr' b 0x10 (by omega))
    (fun b => by rw [e18]; exact hr' b 0x18 (by omega)) (fun T hT' => ?_)
  clear hT
  refine stLdpPost hT' hlt hal 0xadb0 0x50#64 0x100bdb4#64 rfl
    (fun b => by simpa using hr' b 0 (by omega)) (fun b => hr' b 8 (by omega)) (fun T hT => ?_)
  clear hT'
  rw [hB] at hT
  have hle : ∀ b, SP.toNat ≤ (s b).sp.toNat := fun b => by rw [hsp b]; exact Nat.le_refl _
  refine Q812CF4.gst0 hT hle hra 0xadb4 (.ret (.gpr 30#5)) [] (fun b => { T b with pc := Y }) rfl
    (fun b => by rw [x_ret, (hT b).regs]; simp [upd, hY b])
    (fun b => Q812W2.e_nil _ _ _ (hT b).dit rfl rfl) Q772.clean_nil (H _ (fun b => ?_))
  have h := hT b
  refine ⟨rfl, h.sp, h.mem, fun j => ?_, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp,
    h.fpsr, h.excl, h.os, h.code⟩
  show (T b).regs.read j = _
  rw [h.regs j]
  unfold upd
  by_cases hj : j = 30#5 <;> simp [hj, hY b]

/-! ## The stop of a path without system calls -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem rw_frozen {m : Memory} {a : BitVec 64} (h : IsRw m a) {q : Perm} (hq : m.perm a = some q) :
    q.frozen = false := by
  rw [h.1] at hq; cases hq; rfl

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_I
/-!
# q812 `__malloc_alloc_meta` (Brief R): the frame's memory, the slots' bytes, and the stop of the
free-ring pop

* `fM_wrote`, `keepF64`: the prologue's frame only writes the 80 bytes below `sp`;
* `slotByte`: the bytes of a carved or ready `meta` slot that is not in flight are read-write,
  off the image and `others`, and in the call's footprint;
* `popFin`: `QA` at the return of the pop, from the final memory's words.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem keepF64 (c : AC env p s) (b : Bool) {x v : BitVec 64}
    (hx : ∀ i, i < 8 → ¬ env.others (x + BitVec.ofNat 64 i)) (h : U64At (s b).mem x v) :
    U64At (fM (s b) (fB (s false).sp)) x v :=
  bytesAt_wrote (fM_wrote_q837l c b)
    (fun i hi hw => hx i (by rw [len_leBytes64_q837l] at hi; exact hi) (c.winOth b hw)) h

/-- The frame's two runs agree outside the output secrets. -/
theorem fM_ML (c : AC env p s) :
    ML (mSecOut p (fun i => i = 0#5) (s false)).mem (fM (s false) (fB (s false).sp))
      (fM (s true) (fB (s false).sp)) := by
  have h80 := c.sp80_q837l
  have hA : ∀ o, o + 8 ≤ 0x50 → Q772.InSet (mSecOut p (fun i => i = 0#5) (s false)).mem
      (fB (s false).sp + BitVec.ofNat 64 o) 8 := fun o ho i hi =>
    Or.inr (c.win false (win50_set_q837l h80 o ho i hi))
  have h0 : ML (mSecOut p (fun i => i = 0#5) (s false)).mem (s false).mem (s true).mem :=
    fun a ha => c.low.2.2.2.2.2.2.1 a (fun h => ha (Or.inl h))
  have e18 : fB (s false).sp + 0x10#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x18 := by
    bv_omega
  unfold fM
  exact (((h0.w64in (by simpa using hA 0 (by omega)) _ _).w64in (hA 8 (by omega)) _ _).w64in
    (hA 0x10 (by omega)) _ _).w64in (by rw [e18]; exact hA 0x18 (by omega)) _ _

/-- The bytes of a `meta_area` page are read-write. -/
theorem meta_rw {m : Memory} {st : MallocngState}
    (h : ∀ ma ∈ st.metaAreas, MetaAreaRep m st.secret ma) {a : BitVec 64}
    (ha : InMetaArea st a) : IsRw m a := by
  obtain ⟨ma, hma, hr⟩ := ha
  have := (h ma hma).1 (a.toNat - ma.base.toNat) (by unfold InRange at hr; omega)
  have e : ma.base + BitVec.ofNat 64 (a.toNat - ma.base.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    unfold InRange at hr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (show a.toNat - ma.base.toNat < 2 ^ 64 by omega)]
    rw [show ma.base.toNat + (a.toNat - ma.base.toNat) = a.toNat by omega]
    exact Nat.mod_eq_of_lt a.isLt
  rwa [e] at this

/-- The bytes of a slot not in flight. -/
theorem slotByte (c : AC env p s) {x : BitVec 64} (hx : SlotAt p.st x) (hfl : ∀ f ∈ p.fl, f ≠ x)
    {a : BitVec 64} (ha : InRange x 40 a) (b : Bool) :
    IsRw (s b).mem a ∧ ¬ InImage a ∧ ¬ env.others a ∧
      (InMRegion p.st p.rs a ∧ ¬ InLive p.L a ∧ ¬ InFlight p.fl a) := by
  have hsi := c.si_q837l
  have hb := c.mb_q837l b
  have hoff := slot_off hsi hb.2.1 hb.2.2.1 hx ha
  have hm := slot_meta hsi hx ha
  refine ⟨meta_rw (fun ma hma => hb.1.2.1 ma hma) hm, hoff.2.2.2, hoff.2.2.1,
    Or.inr (Or.inl hm), hoff.2.1, ?_⟩
  rintro ⟨f, hf, hfa⟩
  have hF := hb.2.2.2.2.2.2.2.2.2.2.1
  have hfs : SlotAt p.st f := (show SlotOf p.st f from (hF.2 f hf).1).at hsi
  exact slot_sep hsi hx hfs (fun e => hfl f hf e.symm) ha hfa

theorem ring_notFl (c : AC env p s) {x : BitVec 64} (hx : x ∈ p.st.freeMetaRing) :
    ∀ f ∈ p.fl, f ≠ x := fun f hf e =>
  ((c.mb_q837l false).2.2.2.2.2.2.2.2.2.2.1.2 f hf).2.1 (e ▸ hx)

theorem ctx16_mut {a : BitVec 64} {o : Nat} (ho : o + 8 ≤ 0x50)
    (ha : InRange (mallocCtxAddr + BitVec.ofNat 64 o) 8 a) : CtxMut a := by
  left
  unfold InRange at ha ⊢
  have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
  rw [toNat_add_ofNat_q837l _ _ (by omega), e] at ha
  rw [e]; omega

theorem ctx_byte_fp {a : BitVec 64} (h : CtxMut a) : HeapStatic a ∧ InImage a :=
  ⟨ctxMut_static h, heapStatic_image (ctxMut_static h)⟩

/-! ## The stop of the pop -/

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_J
/-!
# q812 `__malloc_alloc_meta` (Brief R): word bookkeeping and the registers at the return

* slot and context words: their bytes, their writability, and when two of them are apart;
* `frameRd`: the frame read back through writes off `others`;
* `retRegs`: the callee-saved registers at the return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

/-- The callee-saved registers after `retRun`. -/
theorem retRegs {u x : BitVec 5 → BitVec 64} (A R19 R20 R29 Y : BitVec 64) (h19 : R19 = x 19#5)
    (h20 : R20 = x 20#5) (h29 : R29 = x 29#5) (h30 : Y = x 30#5)
    (hu : ∀ j : BitVec 5, 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → u j = x j) :
    ∀ j : BitVec 5, 19 ≤ j.toNat →
      upd (upd (upd (upd (upd u 0#5 A) 19#5 R19) 20#5 R20) 29#5 R29) 30#5 Y j = x j := by
  intro j hj
  unfold upd
  by_cases e30 : j = 30#5
  · rw [if_pos e30, e30, h30]
  rw [if_neg e30]
  by_cases e29 : j = 29#5
  · rw [if_pos e29, e29, h29]
  rw [if_neg e29]
  by_cases e20 : j = 20#5
  · rw [if_pos e20, e20, h20]
  rw [if_neg e20]
  by_cases e19 : j = 19#5
  · rw [if_pos e19, e19, h19]
  rw [if_neg e19, if_neg (by rintro rfl; simp at hj)]
  refine hu j ?_ e29 e30
  have a19 : j.toNat ≠ 19 := fun e => e19 (BitVec.eq_of_toNat_eq e)
  have a20 : j.toNat ≠ 20 := fun e => e20 (BitVec.eq_of_toNat_eq e)
  omega

/-! ## Words -/

theorem slot_in {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x)
    {o i : Nat} (hoi : o + i < 40) : InRange x 40 (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have := slot_ne0 hsi hx
  unfold InRange; rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]; omega

/-- Two slot words apart: the bytes of the word at `x + o1` lie off the word at `y + o2`. -/
theorem sw_ap {st : MallocngState} (hsi : StateInv st) {x y : BitVec 64} (hx : SlotAt st x)
    (hy : SlotAt st y) {o1 o2 : Nat} (h1 : o1 + 8 ≤ 40) (h2 : o2 + 8 ≤ 40)
    (hne : x ≠ y ∨ o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) :
    ∀ i, i < 8 → ¬ InRange (y + BitVec.ofNat 64 o2) 8 (x + BitVec.ofNat 64 o1 + BitVec.ofNat 64 i) :=
  fun i hi => word_apart hsi hx hy h1 h2 hne (inRange_add_q837l (by
    have := slot_ne0 hsi hx; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega) hi)

theorem sw_ap0 {st : MallocngState} (hsi : StateInv st) {x y : BitVec 64} (hx : SlotAt st x)
    (hy : SlotAt st y) {o2 : Nat} (h2 : o2 + 8 ≤ 40) (hne : x ≠ y ∨ 8 ≤ o2) :
    ∀ i, i < 8 → ¬ InRange (y + BitVec.ofNat 64 o2) 8 (x + BitVec.ofNat 64 i) := by
  intro i hi
  have := sw_ap hsi hx hy (o1 := 0) (by omega) h2
    (by rcases hne with h | h; exact Or.inl h; exact Or.inr (Or.inl (by omega))) i hi
  rwa [← add0] at this

theorem sw_ap0' {st : MallocngState} (hsi : StateInv st) {x y : BitVec 64} (hx : SlotAt st x)
    (hy : SlotAt st y) {o1 : Nat} (h1 : o1 + 8 ≤ 40) (hne : x ≠ y ∨ 8 ≤ o1) :
    ∀ i, i < 8 → ¬ InRange y 8 (x + BitVec.ofNat 64 o1 + BitVec.ofNat 64 i) := by
  intro i hi
  have := sw_ap hsi hx hy (o2 := 0) h1 (by omega)
    (by rcases hne with h | h; exact Or.inl h; exact Or.inr (Or.inr (by omega))) i hi
  rwa [← add0] at this

theorem sw_ap00 {st : MallocngState} (hsi : StateInv st) {x y : BitVec 64} (hx : SlotAt st x)
    (hy : SlotAt st y) (hne : x ≠ y) :
    ∀ i, i < 8 → ¬ InRange y 8 (x + BitVec.ofNat 64 i) := by
  intro i hi
  have := sw_ap0 hsi hx hy (o2 := 0) (by omega) (Or.inl hne) i hi
  rwa [← add0] at this

/-- A context word's bytes lie off every slot word. -/
theorem cw_ap {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {y : BitVec 64}
    (hy : SlotAt st y) {o2 : Nat} (h2 : o2 + 8 ≤ 40) {c0 : Nat} (hc : c0 + 8 ≤ 0x3a0) :
    ∀ i, i < 8 → ¬ InRange (y + BitVec.ofNat 64 o2) 8
      (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := fun i hi ha =>
  (slot_off hsi hsep habs hy (slot_word hsi hy h2 ha)).2.2.2 (ctx_image_q837l (ctx_word_q837l c0 i (by omega)))

theorem cw_ap0 {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {y : BitVec 64}
    (hy : SlotAt st y) {c0 : Nat} (hc : c0 + 8 ≤ 0x3a0) :
    ∀ i, i < 8 → ¬ InRange y 8 (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := by
  intro i hi
  have := cw_ap hsi hsep habs hy (o2 := 0) (by omega) hc i hi
  rwa [← add0] at this

/-- A slot word's bytes lie off every context word. -/
theorem sc_ap {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {x : BitVec 64}
    (hx : SlotAt st x) {o1 : Nat} (h1 : o1 + 8 ≤ 40) {c0 : Nat} (hc : c0 + 8 ≤ 0x3a0) :
    ∀ i, i < 8 → ¬ InRange (mallocCtxAddr + BitVec.ofNat 64 c0) 8
      (x + BitVec.ofNat 64 o1 + BitVec.ofNat 64 i) := fun i hi ha => by
  have h1' : InRange mallocCtxAddr 0x3a0 (x + BitVec.ofNat 64 o1 + BitVec.ofNat 64 i) := by
    unfold InRange at ha ⊢
    have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
    rw [toNat_add_ofNat_q837l _ _ (by omega), e] at ha; rw [e]; omega
  exact (slot_off hsi hsep habs hx (slot_in hsi hx (by omega))).2.2.2 (ctx_image_q837l h1')

theorem sc_ap0 {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {x : BitVec 64}
    (hx : SlotAt st x) {c0 : Nat} (hc : c0 + 8 ≤ 0x3a0) :
    ∀ i, i < 8 → ¬ InRange (mallocCtxAddr + BitVec.ofNat 64 c0) 8 (x + BitVec.ofNat 64 i) := by
  intro i hi
  have := sc_ap hsi hsep habs hx (o1 := 0) (by omega) hc i hi
  rwa [← add0] at this

/-- Overflow bounds. -/
theorem slot_of {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x)
    {o : Nat} (ho : o + 8 ≤ 40) : (x + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64 := by
  have := slot_ne0 hsi hx; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

theorem slot_of0 {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x) :
    x.toNat + 8 ≤ 2 ^ 64 := by
  have := slot_ne0 hsi hx; omega

theorem ctx_of8 {c0 : Nat} (hc : c0 + 8 ≤ 0x3a0) :
    (mallocCtxAddr + BitVec.ofNat 64 c0).toNat + 8 ≤ 2 ^ 64 := by
  have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
  rw [toNat_add_ofNat_q837l _ _ (by omega), e]; omega

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- A slot word of a slot not in flight is read-write at the entry. -/
theorem slotRw (c : AC env p s) {x : BitVec 64} (hx : SlotAt p.st x) (hfl : ∀ f ∈ p.fl, f ≠ x)
    {o : Nat} (ho : o + 8 ≤ 40) (b : Bool) : Q772.RwN (s b).mem (x + BitVec.ofNat 64 o) 8 :=
  fun i hi => (slotByte c hx hfl (slot_in c.si_q837l hx (by omega)) b).1

theorem slotRw0 (c : AC env p s) {x : BitVec 64} (hx : SlotAt p.st x) (hfl : ∀ f ∈ p.fl, f ≠ x)
    (b : Bool) : Q772.RwN (s b).mem x 8 := by
  have := slotRw c hx hfl (o := 0) (by omega) b
  rwa [← add0] at this

/-- A slot word kept by the frame. -/
theorem slotF (c : AC env p s) {x : BitVec 64} (hx : SlotAt p.st x) (hfl : ∀ f ∈ p.fl, f ≠ x)
    {o : Nat} (ho : o + 8 ≤ 40) (b : Bool) {v : BitVec 64}
    (h : U64At (s b).mem (x + BitVec.ofNat 64 o) v) :
    U64At (fM (s b) (fB (s false).sp)) (x + BitVec.ofNat 64 o) v :=
  keepF64 c b (fun i hi => (slotByte c hx hfl (slot_in c.si_q837l hx (by omega)) b).2.2.1) h

theorem slotF0 (c : AC env p s) {x : BitVec 64} (hx : SlotAt p.st x) (hfl : ∀ f ∈ p.fl, f ≠ x)
    (b : Bool) {v : BitVec 64} (h : U64At (s b).mem x v) :
    U64At (fM (s b) (fB (s false).sp)) x v := by
  have := slotF c hx hfl (o := 0) (by omega) b (v := v) (by rwa [← add0])
  rwa [← add0] at this

theorem ctxRw (c : AC env p s) (b : Bool) {c0 : Nat} (hc : c0 + 8 ≤ 0x3a0) :
    Q772.RwN (s b).mem (mallocCtxAddr + BitVec.ofNat 64 c0) 8 := fun i hi => by
  have := ctx_rw_q837l (c.mb_q837l b).1.1 (a := mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i)
    (Or.inl (ctx_word_q837l c0 i (by omega)))
  exact this

/-- The frame read back through writes off `others`. -/
theorem frameRd (c : AC env p s) (b : Bool) {HW : BitVec 64 → Prop} {M : Memory}
    (hw : Q772.Wrote HW (fM (s b) (fB (s false).sp)) M) (hHW : ∀ a, HW a → ¬ env.others a) :
    M.read64 (fB (s false).sp) = (s b).regs.read 29 ∧
    M.read64 (fB (s false).sp + 8#64) = (s b).regs.read 30 ∧
    M.read64 (fB (s false).sp + 0x10#64) = (s b).regs.read 19 ∧
    M.read64 (fB (s false).sp + 0x10#64 + 8#64) = (s b).regs.read 20 := by
  have h80 := c.sp80_q837l
  have nh : ∀ o, o + 8 ≤ 0x50 → ∀ i, i < 8 → ¬ HW (fB (s false).sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi hh => hHW _ hh (c.winOth b (win50_set_q837l h80 o ho i hi))
  have rd : ∀ o, o + 8 ≤ 0x50 → M.read64 (fB (s false).sp + BitVec.ofNat 64 o) =
      (fM (s b) (fB (s false).sp)).read64 (fB (s false).sp + BitVec.ofNat 64 o) := fun o ho =>
    Q772.read64_congr_q837l (P := fun a => ¬ HW a) (fun a ha => hw.rd a ha) _ (nh o ho)
  have e18 : fB (s false).sp + 0x10#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x18 := by
    bv_omega
  obtain ⟨f1, f2, f3, f4⟩ := fM_rd_q837l (s b) (fB (s false).sp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := rd 0 (by omega); rw [← add0] at this; rw [this, f1]
  · rw [rd 8 (by omega), f2]
  · rw [rd 0x10 (by omega), f3]
  · rw [e18, rd 0x18 (by omega), ← e18, f4]

theorem fB_ret (SP : BitVec 64) : fB SP + 0x50#64 = SP := by
  unfold fB
  rw [BitVec.add_assoc, show (0xffffffffffffffb0#64 : BitVec 64) + 0x50#64 = 0#64 by decide,
    BitVec.add_zero]

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_K
/-!
# q812 `__malloc_alloc_meta` (Brief R): the free-ring pop, `0x100bb48`–`0x100bb84`, `0x100bc08`

`x19 = ctx.free_meta_head` (nonzero), `x0 = x19->next`; one entry (`next == x19`): the head
cleared; more: `prev->next = next; next->prev = prev`, `ctx.free_meta_head = next`; then the
return (`retRun`) and the stop (`popFin`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sBc sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem in16 {x : BitVec 64} (hx : x.toNat + 16 ≤ 2 ^ 64) {i : Nat} (hi : i < 8) :
    InRange x 16 (x + 8#64 + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [show x + 8#64 + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (8 + i) by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp]
  rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

theorem headD_nx {t : List (BitVec 64)} (ht : t ≠ []) : t.headD 0#64 = rNx t := by
  cases t with
  | nil => exact absurd rfl ht
  | cons _ _ => rfl

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem popW_sw (c : AC env p s) {h : BitVec 64} {t : List (BitVec 64)}
    (hring : p.st.freeMetaRing = h :: t) :
    ∀ a, PopW h t a → CtxMut a ∨ ∃ x, x ∈ p.st.freeMetaRing ∧ InRange x 40 a := by
  have hsi := c.si_q837l
  have memR : ∀ x, x = h ∨ x ∈ t → x ∈ p.st.freeMetaRing := fun x hx => by
    rw [hring]
    rcases hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hx
  intro a ha
  rcases ha with ha | ha | ⟨ht, ha⟩ | ⟨ht, ha⟩
  · exact Or.inl (ctx16_mut (o := 0x10) (by omega) ha)
  · exact Or.inr ⟨h, memR h (Or.inl rfl), slot_word hsi (ring_slot hsi (memR h (Or.inl rfl)))
      (o := 0) (n := 16) (by omega) (by rw [← add0]; exact ha)⟩
  · have hm := getD_mem (t := t) (i := 0) (len_pos ht)
    exact Or.inr ⟨_, memR _ (Or.inr hm), slot_word hsi (ring_slot hsi (memR _ (Or.inr hm)))
      (o := 0) (n := 8) (by omega) (by rw [← add0]; exact ha)⟩
  · have hm := getD_mem (t := t) (i := t.length - 1) (by have := len_pos ht; omega)
    exact Or.inr ⟨_, memR _ (Or.inr hm), slot_word hsi (ring_slot hsi (memR _ (Or.inr hm)))
      (o := 8) (n := 8) (by omega) ha⟩

theorem popW_oth (c : AC env p s) {h : BitVec 64} {t : List (BitVec 64)}
    (hring : p.st.freeMetaRing = h :: t) : ∀ a, PopW h t a → ¬ env.others a := by
  intro a ha
  rcases popW_sw c hring a ha with h1 | ⟨x, hx, hxa⟩
  · exact fun ho => env.others_offImage a ho (ctx_byte_fp h1).2
  · exact (slotByte c (ring_slot c.si_q837l hx) (ring_notFl c hx) hxa false).2.2.1

/-- `0x100bb48`–`0x100bb58`: `x1 = ctx`, `x19 = free_meta_head`, `x0 = x19->next`, the compare. -/
theorem popPre {k : State → State} {Q : (Bool → State) → Prop} (c : AC env p s) {h : BitVec 64}
    {t : List (BitVec 64)} (hring : p.st.freeMetaRing = h :: t) {S : Bool → State}
    (hS : ∀ b, SV (s b) (S b) 0x100bb48#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (fR (s b) (fB (s false).sp) 1#64) none (s b).os)
    (H : ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bb5c#64 (fB (s false).sp)
      (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 h) 0#5
        (ringNext (h :: t) 0)) (some (fsub64 h (ringNext (h :: t) 0))) (s b).os) → TR k s T Q) :
    TR k s S Q := by
  have hsi := c.si_q837l
  have hlt := c.hlt_q837l
  have hmem : h ∈ p.st.freeMetaRing := by rw [hring]; exact List.mem_cons_self
  have hsh := ring_slot hsi hmem
  have hfh := ring_notFl c hmem
  have hne0 : h ≠ 0#64 := (si_freeMeta hsi h hmem).1
  have hC : ∀ b, U64At (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x10#64) h := fun b => by
    have := (c.mb_q837l b).1.1.2.2.2.1
    rw [hring] at this
    exact ctxF_q837l c b (c0 := 0x10) (by omega) this
  have hN : ∀ b, U64At (fM (s b) (fB (s false).sp)) (h + 8#64) (ringNext (h :: t) 0) := fun b => by
    have := (c.mb_q837l b).1.2.2.1
    rw [hring] at this
    exact slotF c hsh hfh (o := 8) (by omega) b (this 0 (by simp)).2
  refine stR_q837l hS hlt 0xab48 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false)
    0x100bb4c#64 1 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc]; simp [fR]) (fun T hT => ?_)
  refine sLd hT hlt 0xab4c .W64 .X64 19 (.Offset (.gpr 1#5) 0x10#64) (mallocCtxAddr + 0x10#64)
    (fun _ => h) rfl (fun b => by simp [(hT b).regs, mallocCtxAddr])
    (fun b => (Q812C.u64_read (hC b)).2) (fun b => by simp [(Q812C.u64_read (hC b)).1])
    (fun T hT' => ?_)
  clear hT
  refine stJ_q837l hT' hlt 0xab50 (.cbz .W64 false (.gpr 19#5) 0x238#64) 0x100bb54#64 rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, hne0]) (fun T hT => ?_)
  clear hT'
  refine sLd hT hlt 0xab54 .W64 .X64 0 (.Offset (.gpr 19#5) 8#64) (h + 8#64)
    (fun _ => ringNext (h :: t) 0) rfl (fun b => by simp [(hT b).regs])
    (fun b => (Q812C.u64_read (hN b)).2) (fun b => by simp [(Q812C.u64_read (hN b)).1])
    (fun T hT' => ?_)
  clear hT
  refine stF hT' hlt 0xab58 (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 0#5) .LSL 0)
    0x100bb5c#64 (fun _ => fsub64 h (ringNext (h :: t) 0)) rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, fsub64]) (fun T hT => ?_)
  exact H T hT

/-- The registers of the pop above `x20` are the entry's. -/
theorem pop_hi (u : State) (B : BitVec 64) (h N : BitVec 64) (w : BitVec 5 → BitVec 64)
    (hw : ∀ j : BitVec 5, 21 ≤ j.toNat →
      w j = upd (upd (upd (fR u B 1#64) 1#5 0x1011218#64) 19#5 h) 0#5 N j) :
    ∀ j : BitVec 5, 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → w j = u.regs.read j := by
  intro j h1 h2 h3
  rw [hw j h1, uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1]
  exact fR_hi_q837l u B 1#64 j h1 h2 h3

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_N
/-!
# q812 `__malloc_alloc_meta` (Brief R): the free ring empty, and the current page's next slot

* `emptyPre`: `0x100bb48`–`0x100bd8c` with the free ring empty: `x19 = 0`, `x0 = avail_meta_count`,
  on to the carve (`0x100bd90`) or, with no slot ready, the slow path (`0x100bc10`);
* `tailRun`: `0x100bd98`–`0x100bda0`, `ctx.avail_meta = x19 + 40`, `ctx.avail_meta_count = x0`;
* `carveFin`, `carveRun`: the carve's stop and run.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sBc sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem ofNat_sub1 (n : Nat) (h : 0 < n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem ctx20 : mallocCtxAddr + 0x18#64 + 8#64 = mallocCtxAddr + 0x20#64 := by decide

/-- `0x100bd98`–`0x100bda0`: `x20 = ctx`, `x1 = x19 + 40`, `stp x1, x0, [x20, #0x18]`. -/
theorem tailRun {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP A C : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) 0x100bd98#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h19 : ∀ b, v b 19#5 = A) (h0 : ∀ b, v b 0#5 = C) (h20 : ∀ b, v b 20#5 = 0x1011000#64)
    (hw : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x18#64) 8)
    (hw' : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x20#64) 8)
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100bda4#64 SP
      (((m b).write64 (mallocCtxAddr + 0x18#64) (A + 40#64)).write64 (mallocCtxAddr + 0x20#64) C)
      (upd (upd (v b) 20#5 0x1011218#64) 1#5 (A + 40#64)) (ps b) (O b)) → TR k s T Q) :
    TR k s S Q := by
  refine stR_q837l hS hlt 0xad98 (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 0x218#12 false)
    0x100bd9c#64 20 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc, h20 b]; simp) (fun T hT => ?_)
  refine stR_q837l hT hlt 0xad9c (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 0x28#12 false)
    0x100bda0#64 1 (fun _ => A + 40#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp [h19 b]) (fun T hT' => ?_)
  clear hT
  refine sStpG hT' hlt 0xada0 (.gpr 1#5) (.gpr 0#5) (.Offset (.gpr 20#5) 0x18#64)
    (mallocCtxAddr + 0x18#64) (fun _ => A + 40#64) (fun _ => C) rfl
    (fun b => by simp [(hT' b).regs, mallocCtxAddr]) hw (fun b => by rw [ctx20]; exact hw' b)
    (fun b => by simp [(hT' b).regs]) (fun b => by simp [(hT' b).regs, h0 b]) (fun T hT => ?_)
  exact H T (fun b => (hT b).cast_q837l rfl rfl (by rw [ctx20]) (fun _ => rfl))

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem cnt_lt (c : AC env p s) : p.st.availMetaCount < 2 ^ 64 := by
  have := c.si_q837l.2.1; unfold META_AREA_NSLOTS at this; omega

/-- `0x100bb48`–`0x100bd8c` with the free ring empty. -/
theorem emptyPre {k : State → State} {Q : (Bool → State) → Prop} (c : AC env p s)
    (hring : p.st.freeMetaRing = []) {S : Bool → State}
    (hS : ∀ b, SV (s b) (S b) 0x100bb48#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (fR (s b) (fB (s false).sp) 1#64) none (s b).os)
    (H1 : 0 < p.st.availMetaCount → ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bd90#64
      (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os) → TR k s T Q)
    (H0 : p.st.availMetaCount = 0 → ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bc10#64
      (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os) → TR k s T Q) :
    TR k s S Q := by
  have hlt := c.hlt_q837l
  have hC : ∀ b, U64At (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x10#64) 0#64 := fun b => by
    have := (c.mb_q837l b).1.1.2.2.2.1
    rw [hring] at this
    exact ctxF_q837l c b (c0 := 0x10) (by omega) this
  have hN : ∀ b, U64At (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x20#64)
      (BitVec.ofNat 64 p.st.availMetaCount) := fun b =>
    ctxF_q837l c b (c0 := 0x20) (by omega) (c.mb_q837l b).1.1.2.2.2.2.2.1
  refine stR_q837l hS hlt 0xab48 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false)
    0x100bb4c#64 1 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc]; simp [fR]) (fun T hT => ?_)
  refine sLd hT hlt 0xab4c .W64 .X64 19 (.Offset (.gpr 1#5) 0x10#64) (mallocCtxAddr + 0x10#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hT b).regs, mallocCtxAddr])
    (fun b => (Q812C.u64_read (hC b)).2) (fun b => by simp [(Q812C.u64_read (hC b)).1])
    (fun T hT' => ?_)
  clear hT
  refine stJ_q837l hT' hlt 0xab50 (.cbz .W64 false (.gpr 19#5) 0x238#64) 0x100bd88#64 rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc]) (fun T hT => ?_)
  clear hT'
  refine sLd hT hlt 0xad88 .W64 .X64 0 (.Offset (.gpr 1#5) 0x20#64) (mallocCtxAddr + 0x20#64)
    (fun _ => BitVec.ofNat 64 p.st.availMetaCount) rfl (fun b => by simp [(hT b).regs, mallocCtxAddr])
    (fun b => (Q812C.u64_read (hN b)).2) (fun b => by simp [(Q812C.u64_read (hN b)).1])
    (fun T hT' => ?_)
  clear hT
  have hlt64 := cnt_lt c
  by_cases h0 : p.st.availMetaCount = 0
  · refine stJ_q837l hT' hlt 0xad8c (.cbz .W64 false (.gpr 0#5) 0xfffffffffffffe84#64) 0x100bc10#64 rfl
      (fun b => by simp [(hT' b).regs, (hT' b).pc, h0]) (fun T hT => ?_)
    exact H0 h0 T hT
  · have hne : BitVec.ofNat 64 p.st.availMetaCount ≠ 0#64 := by
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at this
      exact h0 this
    refine stJ_q837l hT' hlt 0xad8c (.cbz .W64 false (.gpr 0#5) 0xfffffffffffffe84#64) 0x100bd90#64 rfl
      (fun b => by simp [(hT' b).regs, (hT' b).pc, hne]) (fun T hT => ?_)
    exact H1 (Nat.pos_of_ne_zero h0) T hT

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_O
/-!
# q812 `__malloc_alloc_meta` (Brief R): the carve run, `0x100bd90`–`0x100bdb4`

`x19 = ctx.avail_meta`, `x0 = avail_meta_count - 1`, the tail stores (`tailRun`), the return and
`QA` (`carveFin`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sBc sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- Two context words apart. -/
theorem cc_ap {c1 c2 : Nat} (h1 : c1 + 8 ≤ 0x3a0) (h2 : c2 + 8 ≤ 0x3a0)
    (h : c1 + 8 ≤ c2 ∨ c2 + 8 ≤ c1) :
    ∀ i, i < 8 → ¬ InRange (mallocCtxAddr + BitVec.ofNat 64 c2) 8
      (mallocCtxAddr + BitVec.ofNat 64 c1 + BitVec.ofNat 64 i) := by
  intro i hi ha
  rw [add_ofNat_add_q837l, ctx_in c2 8 (c1 + i) (by omega) (by omega)] at ha
  omega

theorem ctx18_in {i : Nat} (hi : i < 16) :
    InRange (mallocCtxAddr + 0x18#64) 16 (mallocCtxAddr + 0x18#64 + BitVec.ofNat 64 i) := by
  rw [add_ofNat_add_q837l]
  exact (ctx_in 0x18 16 (0x18 + i) (by omega) (by omega)).2 (by omega)

theorem ctx20_in {i : Nat} (hi : i < 8) :
    InRange (mallocCtxAddr + 0x18#64) 16 (mallocCtxAddr + 0x20#64 + BitVec.ofNat 64 i) := by
  rw [add_ofNat_add_q837l]
  exact (ctx_in 0x18 16 (0x20 + i) (by omega) (by omega)).2 (by omega)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_R
/-!
# q812 `__malloc_alloc_meta` (Brief R): a new `meta_area` page (the representation)

`NPH`: what a path of the slow path leaves in memory and the OS state before the carve: bytes
changed outside the new mappings `NR` only in the context's mutable words, the old last page's
`next` word and `others`; the new page read-write with its `check` word and `nslots`; the
context's words for `npSt st a`; and the path's own facts about regions (`MSep`,
`AvailInReserve`, `RegionsMapped`, the `PROT_NONE` pages, the program break).
`npBody`: then `StateInv` and `MBody` hold for `npSt st a`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag bytesAt_ag bytesAt_agO bytesAt_agO0)

theorem inRange_off {B x : BitVec 64} {n : Nat} (h : InRange B n x) :
    x = B + BitVec.ofNat 64 (x.toNat - B.toNat) ∧ x.toNat - B.toNat < n := by
  unfold InRange at h
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat - B.toNat < 2 ^ 64 by omega),
    show B.toNat + (x.toNat - B.toNat) = x.toNat by omega]
  exact (Nat.mod_eq_of_lt x.isLt).symm

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_V
/-!
# q812 `__malloc_alloc_meta` (Brief R): the tail's writes

The tail writes `ctx+0x48`, `ctx+0x28`, `ctx+0x38` (no old tail) or the old tail's `next`,
`ctx+0x40`, the new page's first 20 bytes, and then (`tMf`) `ctx+0x18..0x28` and the first slot's
two words, or (`tMx`, the fictitious memory `carveBody` starts from) `ctx+0x18..0x28` only.
`SA0 ⊇ SA1 ⊇ … ⊇ SA4`: the bytes written from each stage on. `Wrote` facts for each stage.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem lazy_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  have e : ∀ m : Memory, m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := fun m => by
    unfold Mem.isLazyFree Mem.vmMeta
    rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl
  rw [e, e, h]

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.CoreImplS
/-!
# q812 `__libc_malloc_impl` (Brief N): stepping tools

`gst0`: one instruction at the entry stack pointer (the prologue's first store, the final `ret`),
not a stop since its pc is not the return address. `stSvcI`, `svKI`: the `L2Kern` `svc` step with
the stack pointer strictly below the entry's in place of a bound on the return address (the
malloc core returns to `0x100b25c` and `0x100cf8c`). `sLd`, `sSt`, `sBc`: loads, stores and
conditional branches. `mmapRunI`: `L2Mmap.mmapRun` with per-run registers (the caller's
callee-saved and scratch registers may hold secrets). `unlockRun`: `__unlock` with the lock word
zero.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem stSvcI {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (eff : List Effect)
    (hdec : decode (Q772.word o) = some (.system false 0#16)) (hg : Q772.Good S)
    (hpc : ∀ b, (S b).pc = pcv)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) = eff)
    (hc : Arm64Ct.Clean eff)
    (h : TR k s (fun b => wrapSvcState (S b) (k (S b))) Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain pcv := by unfold InMain; decide) :
    TR k s S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some (.system false 0#16) := by
    intro b
    rw [hpc b, Arm64Ct.fetch_of_codeAt (kernelProgram k) (base := 0x1001000#64)
      (code := scriptElfAt) (len := 0xe000) (hg b).1 pcv o ha ho h4 (by decide) (by decide)]
    exact hdec
  have hcl' : Arm64Ct.Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_,
    Arm64Ct.ctTraceEquiv_append (Arm64Ct.ctTraceEquiv_of_clean hcl') hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) :=
    Step.exec_svc (hg b).2.1 (hf b) ⟨k (S b), rfl, rfl⟩
  have e : stepEffects (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) =
      .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [Q812Sv.instEffects_svc, he b, hpc b]
  rw [← e]
  exact .step (Q812R3S.nns2 (hg b).2.1 (hpc b) (hsp b) hpv) hstep (hr b)

theorem svKI {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hsp : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (nr x : BitVec 64) (hnro : RegOnly' nr)
    (hdec : decode (Q772.word o) = some (.system false 0#16))
    (hnr : ∀ b, v b 8 = nr)
    (harg : ∀ i : BitVec 5, (i.toNat ≤ 5 ∨ i.toNat = 8) → v false i = v true i)
    (hkr : ∀ b, KRet (S b) (k (S b))) (hx : ∀ b, (k (S b)).regs.read 0 = x)
    (hrun : ∀ b, (k (S b)).status = .Running)
    (h : ∀ T : Bool → State, (∀ b, T b = wrapSvcState (S b) (k (S b))) →
      (∀ b, SV (E b) (T b) (X + 4#64) SP (wrapSvcState (S b) (k (S b))).mem (upd (v b) 0 x) (ps b)
        (k (S b)).os) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hargS : Q812Sv.ArgEq (S false) (S true) := fun i hi => by
    rw [(hS false).regs, (hS true).regs]; exact harg i hi
  have he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) =
      [.svcObs nr (Q812Sv.svcArgs (S false) (wrapSvcState (S false) (k (S false))) nr)] := by
    intro b
    rw [eff_regOnly' _ _ nr (by rw [(hS b).regs]; exact hnr b) hnro (by rw [Q812Sv.wrap_status]; exact hrun b)]
    cases b
    · rfl
    · exact congrArg (fun l => [Effect.svcObs nr l])
        (Q812Sv.svcArgs_eq (s₁' := wrapSvcState (S false) (k (S false)))
          (s₂' := wrapSvcState (S true) (k (S true))) nr hargS
          (by show (k (S false)).regs.read 0 = (k (S true)).regs.read 0; rw [hx, hx])).symm
  refine stSvcI X o _ hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hsp b) he (Q812Sv.clean_svcObs _ _)
    (h _ (fun _ => rfl) (fun b => ?_)) ha ho h4 hpv
  have H := hS b
  have R := kret_svcRet (hkr b)
  exact ⟨by rw [R.pc, H.pc], by rw [R.sp, H.sp], rfl, fun j => by
      by_cases hj : j = 0#5
      · subst hj; show (k (S b)).regs.read 0 = _; rw [hx b]; rfl
      · rw [R.regs j hj, H.regs j]; unfold upd; exact (if_neg hj).symm,
    fun p hp => by rw [R.pstate]; exact H.fl p hp, by rw [R.vregs]; exact H.vregs,
    by rw [R.status]; exact H.status, by rw [R.dit]; exact H.dit, by rw [R.tp]; exact H.tp,
    by rw [R.fpsr]; exact H.fpsr, by rw [R.excl]; exact H.excl, rfl,
    Q812R3S.code_wrap (by rw [H.mem]; exact H.code)⟩

attribute [local irreducible] sxtwV zx

end Q812CI
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_X
/-!
# q812 `__malloc_alloc_meta` (Brief R): `mprotect` from `__malloc_alloc_meta`

`svKI3`: the `svc` step for `mprotect` (`x8 = 226`) with the stack pointer below the entry's and
only the three recorded arguments equal in both runs. `mprotectRunI`: `L2Wrap.mprotectRun` with
per-run registers (`x3`..`x7` and the callee-saved registers may differ) and no bound on the
entry's return address.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd)
open Q812L2

theorem bv5_le2 (i : BitVec 5) (h : i.toNat ≤ 2) : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by
  have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
  rcases this with h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [h]; rfl)))
  · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by rw [h]; rfl)))

theorem svcArgs226 (u u' : State) :
    Q812Sv.svcArgs u u' 226#64 = [u.regs.read 0, u.regs.read 1, u.regs.read 2, u'.regs.read 0] := by
  unfold Q812Sv.svcArgs; simp

theorem svKI3 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hsp : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (x : BitVec 64)
    (hdec : decode (Q772.word o) = some (.system false 0#16))
    (hnr : ∀ b, v b 8 = 226#64)
    (harg : ∀ i : BitVec 5, i.toNat ≤ 2 → v false i = v true i)
    (hkr : ∀ b, KRet (S b) (k (S b))) (hx : ∀ b, (k (S b)).regs.read 0 = x)
    (hrun : ∀ b, (k (S b)).status = .Running)
    (h : ∀ T : Bool → State, (∀ b, T b = wrapSvcState (S b) (k (S b))) →
      (∀ b, SV (E b) (T b) (X + 4#64) SP (wrapSvcState (S b) (k (S b))).mem (upd (v b) 0 x) (ps b)
        (k (S b)).os) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) =
      [.svcObs 226#64 (Q812Sv.svcArgs (S false) (wrapSvcState (S false) (k (S false))) 226#64)] := by
    intro b
    rw [eff_regOnly' _ _ 226#64 (by rw [(hS b).regs]; exact hnr b)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by rw [Q812Sv.wrap_status]; exact hrun b)]
    cases b
    · rfl
    · have e : ∀ b, (wrapSvcState (S b) (k (S b))).regs.read 0 = x := fun b => hx b
      rw [svcArgs226, svcArgs226, e, e]
      simp only [(hS false).regs, (hS true).regs, harg 0 (by decide), harg 1 (by decide),
        harg 2 (by decide)]
  refine Q812CI.stSvcI X o _ hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hsp b) he (Q812Sv.clean_svcObs _ _)
    (h _ (fun _ => rfl) (fun b => ?_)) ha ho h4 hpv
  have H := hS b
  have R := kret_svcRet (hkr b)
  exact ⟨by rw [R.pc, H.pc], by rw [R.sp, H.sp], rfl, fun j => by
      by_cases hj : j = 0#5
      · subst hj; show (k (S b)).regs.read 0 = _; rw [hx b]; rfl
      · rw [R.regs j hj, H.regs j]; unfold upd; exact (if_neg hj).symm,
    fun p hp => by rw [R.pstate]; exact H.fl p hp, by rw [R.vregs]; exact H.vregs,
    by rw [R.status]; exact H.status, by rw [R.dit]; exact H.dit, by rw [R.tp]; exact H.tp,
    by rw [R.fpsr]; exact H.fpsr, by rw [R.excl]; exact H.excl, rfl,
    Q812R3S.code_wrap (by rw [H.mem]; exact H.code)⟩

theorem mp_restoreI (v av : BitVec 5 → BitVec 64) (A y29 y30 : BitVec 64)
    (h29 : y29 = v 29) (h30 : y30 = v 30) (j : BitVec 5) :
    upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd v 4 0x1010000#64)
      3 (av 0#5)) 29 A) 4 4096#64) 8 226#64) 2 (sxtwV (av 2#5))) 0 0xfff#64) 4 0xfffffffffffff000#64)
      1 (0xfff#64 + av 1#5)) 0 (av 0#5 &&& 0xfffffffffffff000#64)) 3 (av 0#5 + (0xfff#64 + av 1#5))) 1
      ((av 0#5 + (0xfff#64 + av 1#5)) &&& 0xfffffffffffff000#64)) 1 (mpL av)) 0 0#64) 30 0x100d20c#64)
      29 y29) 30 y30 j = mpRegsI v av j := by
  unfold mpRegsI
  simp only [upd_apply]
  by_cases a30 : j = 30#5
  · subst a30; simp [h30]
  by_cases a29 : j = 29#5
  · subst a29; simp [h29]
  by_cases a8 : j = 8#5
  · subst a8; simp
  by_cases a4 : j = 4#5
  · subst a4; simp
  by_cases a3 : j = 3#5
  · subst a3; simp
  by_cases a0 : j = 0#5
  · subst a0; simp
  by_cases a1 : j = 1#5
  · subst a1; simp
  by_cases a2 : j = 2#5
  · subst a2; simp
  simp [a30, a29, a8, a4, a3, a0, a1, a2]

theorem mprotectRunI {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64} {av : BitVec 5 → BitVec 64} {r : BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} (hk : KernelOk k)
    (hS : ∀ b, SV (E b) (S b) 0x100d1cc#64 B (m b) (v b) (ps b) (O b))
    (hva : ∀ b (i : BitVec 5), i.toNat ≤ 2 → v b i = av i) (hr30 : ∀ b, v b 30 = r)
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x30 ≤ B.toNat)
    (hpw : ∀ i, i < 8 → ¬ Win B 0x10 (BitVec.ofNat 64 0x1010fa8 + BitVec.ofNat 64 i))
    (hW : ∀ b a, Win B 0x30 a → IsRw (m b) a)
    (hpg : ∀ b, (m b).read64 0x1010fa8#64 = 4096#64) (hpr : ∀ b, Q772.RwN (m b) 0x1010fa8#64 8)
    (hok : ∀ b (u : State), u.regs.read 0#5 = mpA av → u.regs.read 1#5 = mpL av →
      u.regs.read 2#5 = sxtwV (av 2#5) → u.regs.read 8#5 = 226#64 →
      Q772.Wrote (Win B 0x30) (m b) u.mem → u.os = O b → u.status = .Running →
      (execMprotect u).regs.read 0 = 0#64 ∧ (execMprotect u).status = .Running)
    (hD : ∀ a, Win B 0x30 a → ¬ (a - untaggedAddr (mpA av)).toNat < pageAlignUp (mpL av).toNat)
    (h : ∀ (T U : Bool → State) (M : Bool → Memory),
      (∀ b, Q772.Wrote (Win B 0x30) (m b) (U b).mem) →
      (∀ b, (U b).regs.read 0#5 = mpA av ∧ (U b).regs.read 1#5 = mpL av ∧
        (U b).regs.read 2#5 = sxtwV (av 2#5)) → (∀ b, (U b).os = O b) →
      (∀ b, k (U b) = execMprotect (U b)) →
      (∀ b, Q772.Wrote (Win B 0x30) (wrapSvcState (U b) (k (U b))).mem (M b)) →
      (∀ b, SV (E b) (T b) r B (M b) (mpRegsI (v b) av) none (k (U b)).os) → TR k s T Q) :
    TR k s S Q := by
  have h10 : 0x10 ≤ B.toNat := by omega
  have hAn : (B + 0xfffffffffffffff0#64).toNat = B.toNat - 0x10 :=
    toNat_subc B 0x10 h10 (by decide) (by decide)
  have hA8 : (B + 0xfffffffffffffff0#64 + 8#64).toNat = B.toNat - 0x10 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hAl : (B + 0xfffffffffffffff0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (B + 0xfffffffffffffff0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have hA20 : 0x20 ≤ (B + 0xfffffffffffffff0#64).toNat := by rw [hAn]; omega
  have sAB : ∀ a, Win (B + 0xfffffffffffffff0#64) 0x20 a → Win B 0x30 a :=
    fun a => win_mono (by rw [hAn]; omega) (by rw [hAn]; omega)
  have sBB : ∀ a, Win B 0x10 a → Win B 0x30 a := fun a => win_mono (Nat.le_refl _) (by omega)
  have nAB : ∀ a, Win B 0x10 a → ¬ Win (B + 0xfffffffffffffff0#64) 0x20 a := by
    intro a h1 h2; unfold Win at h1 h2; rw [hAn] at h2; omega
  have w0 : ∀ b, Q772.RwN (m b) (B + 0xfffffffffffffff0#64) 8 := fun b =>
    win_rw (o := 0) (fun a ha => hW b a (sBB a ha)) (by rw [hAn]; rfl) (by omega) h10
  have w8 : ∀ b, Q772.RwN (m b) (B + 0xfffffffffffffff0#64 + 8#64) 8 := fun b =>
    win_rw (o := 8) (fun a ha => hW b a (sBB a ha)) hA8 (by omega) h10
  have i0 : Q772.InSet (Win B 0x10) (B + 0xfffffffffffffff0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) h10
  have i8 : Q772.InSet (Win B 0x10) (B + 0xfffffffffffffff0#64 + 8#64) 8 :=
    win_set (o := 8) hA8 (by omega) h10
  -- stp x29, x30, [sp, #-0x10]!
  refine stStpPre hS hlt hal 0xc1cc 0xfffffffffffffff0#64 0x100d1d0#64 rfl w0 w8 (fun T1 h1 => ?_)
  have W1 : ∀ b, Q772.Wrote (Win B 0x10) (m b) (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)) := fun b =>
    Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (w0 b)) _ _ i8 (w8 b)
  -- adrp x4, 0x1010000
  refine stR_q837l h1 hlA 0xc1d0 (.adr true (.gpr 4#5) 0x3000#64) 0x100d1d4#64 4 (fun _ => 0x1010000#64) rfl
    (fun b => by
      rw [x_adrp _ _ _ rfl, (h1 b).pc,
        show (0x100d1d0#64 &&& 0xfffffffffffff000#64) + 0x3000#64 = 0x1010000#64 by decide]
      rfl) (fun T2 h2 => ?_)
  -- mov x3, x0
  refine stR_q837l h2 hlA 0xc1d4 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 0#5) .LSL 0) 0x100d1d8#64 3
    (fun _ => av 0#5) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T2 b).regs.read 0#5 = av 0#5 from ((h2 b).regs 0#5).trans (hva b 0#5 (by decide)), (h2 b).pc]
      rfl) (fun T3 h3 => ?_)
  -- mov x29, sp
  refine stR_q837l h3 hlA 0xc1d8 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100d1dc#64 29
    (fun _ => B + 0xfffffffffffffff0#64) rfl
    (fun b => by
      rw [Q812W2.x_movsp, show (T3 b).regs.write 29 (T3 b).sp =
        (T3 b).regs.write 29 (B + 0xfffffffffffffff0#64) by rw [(h3 b).sp], (h3 b).pc]
      rfl) (fun T4 h4 => ?_)
    (hi := fun e => by cases e)
  -- ldr x4, [x4, #0xfa8]
  have hpg1 : ∀ b, (T4 b).mem.read64 0x1010fa8#64 = 4096#64 := fun b => by
    rw [(h4 b).mem]
    exact (Q772.read64_congr_q837l (P := fun x => ¬ Win B 0x10 x) (fun x hx => (W1 b).rd x hx) _
      (fun i hi => hpw i hi)).trans (hpg b)
  have hal4 : ∀ b, checkAddrSPAligned (T4 b) (.Offset (.gpr 4#5) 0xfa8#64) = true := fun b => rfl
  have hea4 : ∀ b, evalAddrMode (T4 b) (.Offset (.gpr 4#5) 0xfa8#64) = (0x1010fa8#64, none) := fun b => by
    show ((T4 b).readReg64 (.gpr 4#5) + 0xfa8#64, none) = _
    rw [Q812Sv.readReg64_gpr _ _ (by decide), show (T4 b).regs.read 4#5 = 0x1010000#64 from (h4 b).regs 4#5]
    rfl
  have hr4 : ∀ b, (T4 b).mem.canRead 0x1010fa8#64 MemWidth.X64.bytes = true := fun b => by
    rw [(h4 b).mem]; exact Q772.canRead_rw ((W1 b).rwN (hpr b))
  refine stL h4 hlA 0xc1dc (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 4#5) 0xfa8#64)) 0x100d1e0#64
    (B + 0xfffffffffffffff0#64) (fun b => (T4 b).regs.write 4 4096#64)
    (fun b => upd (upd (upd (upd (v b) 4 0x1010000#64) 3 (av 0#5)) 29 (B + 0xfffffffffffffff0#64)) 4 4096#64)
    [.memRead 0x1010fa8#64 MemWidth.X64.bytes] rfl
    (fun b => by
      rw [Q772.exec_ldr (T4 b) .W64 .X64 4#5 _ 0x1010fa8#64 4096#64 rfl (hal4 b) (hea4 b) (hr4 b) (hpg1 b),
        (h4 b).sp, (h4 b).pc]
      rfl)
    (fun b j => by
      show ((T4 b).regs.write 4 4096#64).read j = _
      rw [rd_wr, (h4 b).regs]; rfl)
    (fun b => Q772.eff_ldr _ _ .W64 .X64 _ _ 0x1010fa8#64 (h4 b).dit (hal4 b) (by rw [hea4 b]) (hr4 b))
    (Q772.clean_read _ _) (fun T5 h5 => ?_)
  -- movz x8, #226
  refine stR_q837l h5 hlA 0xc1e0 (.moveWide .W64 .MOVZ (.gpr 8#5) 0xe2#16 0) 0x100d1e4#64 8
    (fun _ => 226#64) rfl
    (fun b => by rw [x_movz _ _ _ rfl, (h5 b).pc]; rfl) (fun T6 h6 => ?_)
  -- sxtw x2, w2
  refine stR_q837l h6 hlA 0xc1e4 (.bitfield .W64 .SBFM (.gpr 2#5) (.gpr 2#5) 0 31) 0x100d1e8#64 2
    (fun _ => sxtwV (av 2#5)) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T6 b).regs.read 2#5 = av 2#5 from ((h6 b).regs 2#5).trans (hva b 2#5 (by decide)), (h6 b).pc]
      rfl) (fun T7 h7 => ?_)
  -- sub x0, x4, #1
  refine stR_q837l h7 hlA 0xc1e8 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 4#5) 1#12 false) 0x100d1ec#64 0
    (fun _ => 0xfff#64) rfl
    (fun b => by
      rw [x_subi _ _ _ _ rfl rfl, show (T7 b).regs.read 4#5 = 4096#64 from (h7 b).regs 4#5, (h7 b).pc,
        show (4096#64 : BitVec 64) - BitVec.setWidth 64 1#12 = 0xfff#64 by decide]
      rfl) (fun T8 h8 => ?_)
  -- neg x4, x4
  refine stR_q837l h8 hlA 0xc1ec (.addSubShift .W64 .SUB (.gpr 4#5) .xzr (.gpr 4#5) .LSL 0) 0x100d1f0#64 4
    (fun _ => 0xfffffffffffff000#64) rfl
    (fun b => by
      rw [x_neg _ _ _ rfl rfl, show (T8 b).regs.read 4#5 = 4096#64 from (h8 b).regs 4#5, (h8 b).pc,
        show -(4096#64 : BitVec 64) = 0xfffffffffffff000#64 by decide]
      rfl) (fun T9 h9 => ?_)
  -- add x1, x0, x1
  refine stR_q837l h9 hlA 0xc1f0 (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) 0x100d1f4#64 1
    (fun _ => 0xfff#64 + av 1#5) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, show (T9 b).regs.read 0#5 = 0xfff#64 from (h9 b).regs 0#5,
        show (T9 b).regs.read 1#5 = av 1#5 from ((h9 b).regs 1#5).trans (hva b 1#5 (by decide)), (h9 b).pc]
      rfl) (fun T10 h10 => ?_)
  -- and x0, x3, x4
  refine stR_q837l h10 hlA 0xc1f4 (.logicalShift .W64 .AND (.gpr 0#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) 0x100d1f8#64 0
    (fun _ => av 0#5 &&& 0xfffffffffffff000#64) rfl
    (fun b => by
      rw [x_andr _ _ _ _ rfl rfl rfl, show (T10 b).regs.read 3#5 = av 0#5 from (h10 b).regs 3#5,
        show (T10 b).regs.read 4#5 = 0xfffffffffffff000#64 from (h10 b).regs 4#5, (h10 b).pc]
      rfl) (fun T11 h11 => ?_)
  -- add x3, x3, x1
  refine stR_q837l h11 hlA 0xc1f8 (.addSubShift .W64 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 1#5) .LSL 0) 0x100d1fc#64 3
    (fun _ => av 0#5 + (0xfff#64 + av 1#5)) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, show (T11 b).regs.read 3#5 = av 0#5 from (h11 b).regs 3#5,
        show (T11 b).regs.read 1#5 = 0xfff#64 + av 1#5 from (h11 b).regs 1#5, (h11 b).pc]
      rfl) (fun T12 h12 => ?_)
  -- and x1, x3, x4
  refine stR_q837l h12 hlA 0xc1fc (.logicalShift .W64 .AND (.gpr 1#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) 0x100d200#64 1
    (fun _ => (av 0#5 + (0xfff#64 + av 1#5)) &&& 0xfffffffffffff000#64) rfl
    (fun b => by
      rw [x_andr _ _ _ _ rfl rfl rfl, show (T12 b).regs.read 3#5 = av 0#5 + (0xfff#64 + av 1#5) from
        (h12 b).regs 3#5, show (T12 b).regs.read 4#5 = 0xfffffffffffff000#64 from (h12 b).regs 4#5,
        (h12 b).pc]
      rfl) (fun T13 h13 => ?_)
  -- sub x1, x1, x0
  refine stR_q837l h13 hlA 0xc200 (.addSubShift .W64 .SUB (.gpr 1#5) (.gpr 1#5) (.gpr 0#5) .LSL 0) 0x100d204#64 1
    (fun _ => mpL av) rfl
    (fun b => by
      rw [x_subr _ _ _ _ rfl rfl rfl, show (T13 b).regs.read 1#5 =
        (av 0#5 + (0xfff#64 + av 1#5)) &&& 0xfffffffffffff000#64 from (h13 b).regs 1#5,
        show (T13 b).regs.read 0#5 = av 0#5 &&& 0xfffffffffffff000#64 from (h13 b).regs 0#5, (h13 b).pc]
      rfl) (fun T14 h14 => ?_)
  -- the kernel's mprotect at the svc
  have W14 : ∀ b, Q772.Wrote (Win B 0x30) (m b) (T14 b).mem := fun b => by
    rw [(h14 b).mem]; exact (W1 b).mono_q837l sBB
  have e0 : ∀ b, (T14 b).regs.read 0#5 = mpA av := fun b => (h14 b).regs 0#5
  have e1 : ∀ b, (T14 b).regs.read 1#5 = mpL av := fun b => (h14 b).regs 1#5
  have e2 : ∀ b, (T14 b).regs.read 2#5 = sxtwV (av 2#5) := fun b => (h14 b).regs 2#5
  have e8 : ∀ b, (T14 b).regs.read 8#5 = 226#64 := fun b => (h14 b).regs 8#5
  have KM : ∀ b, k (T14 b) = execMprotect (T14 b) := fun b => k_mprotect hk _ (e8 b)
  have OK := fun b => hok b (T14 b) (e0 b) (e1 b) (e2 b) (e8 b) (W14 b) (h14 b).os (h14 b).status
  -- svc #0
  refine svKI3 h14 hlA 0xc204 0#64 rfl
    (fun b => rfl) (fun i hi => by rcases bv5_le2 i hi with rfl | rfl | rfl <;> rfl)
    (fun b => by rw [KM b]; exact mprotect_ret _ (OK b).2)
    (fun b => by rw [KM b]; exact (OK b).1)
    (fun b => by rw [KM b]; exact (OK b).2)
    (fun T15 hT15 h15 => ?_)
  -- the kernel's memory on the stack
  have CK : ∀ b a, Win B 0x30 a → (wrapSvcState (T14 b) (k (T14 b))).mem.cells a = (T14 b).mem.cells a :=
    fun b a ha => by
      rw [Q812Sv.wrap_cells]
      split
      · rfl
      · rw [KM b]; exact mprotect_cells_out _ a (by rw [e0, e1]; exact hD a ha)
  have WK : ∀ b a, Win B 0x30 a → IsRw (wrapSvcState (T14 b) (k (T14 b))).mem a := fun b a ha =>
    cells_isRw (CK b a ha) ((W14 b).isRw_q837l (hW b a ha))
  -- bl __syscall_ret
  refine stR_q837l h15 hlA 0xc208 (.bl 0xffffffffffffdff4#64) 0x100b1fc#64 30 (fun _ => 0x100d20c#64) rfl
    (fun b => by rw [x_bl, (h15 b).pc]; rfl) (fun T16 h16 => ?_)
  refine sysretRun (r := 0x100d20c#64) (x := 0#64) h16 hlA hAl hA20 (fun b a ha => WK b a (sAB a ha))
    (fun b => rfl) (fun b => rfl) (by decide) (fun T17 M17 W17 h17 => ?_)
  have R17 : ∀ b a, Win B 0x10 a → (M17 b).read8 a = (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)).read8 a := fun b a ha => by
    rw [(W17 b).rd a (nAB a ha), cells_read8 (CK b a (sBB a ha)), (h14 b).mem]
  have rd : ∀ b (x : BitVec 64), Q772.InSet (Win B 0x10) x 8 → (M17 b).read64 x =
      (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)).read64 x := fun b x hx =>
    Q772.read64_congr_q837l (P := Win B 0x10) (fun a ha => R17 b a ha) x hx
  have F := fun b => rd_frame3 (m b) (B + 0xfffffffffffffff0#64) (v b 29) (v b 30) 0#64 (by rw [hAn]; omega)
  have F0 : ∀ b, (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)).read64 (B + 0xfffffffffffffff0#64) = v b 29 := fun b => by
    rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  have F8 : ∀ b, (((m b).write64 (B + 0xfffffffffffffff0#64) (v b 29)).write64
      (B + 0xfffffffffffffff0#64 + 8#64) (v b 30)).read64 (B + 0xfffffffffffffff0#64 + 8#64) = v b 30 :=
    fun b => Q772.read64_write64_same _ _ _
  have WM : ∀ b a, Win B 0x30 a → IsRw (M17 b) a := fun b a ha => (W17 b).isRw_q837l (WK b a ha)
  have rw8 : ∀ b x, Q772.InSet (Win B 0x10) x 8 → Q772.RwN (M17 b) x 8 :=
    fun b x hx i hi => WM b _ (sBB _ (hx i hi))
  -- ldp x29, x30, [sp], #0x10
  refine stLdpPost h17 hlA hAl 0xc20c 0x10#64 0x100d210#64 rfl
    (fun b => rw8 b _ i0) (fun b => rw8 b _ i8) (fun T18 h18 => ?_)
  have hSP : B + 0xfffffffffffffff0#64 + 0x10#64 = B := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero B
  have H18 := fun b => (h18 b).cast_q837l rfl hSP rfl
    (mp_restoreI (v b) av _ _ _ ((rd b _ i0).trans (F0 b)) ((rd b _ i8).trans (F8 b)))
  -- ret
  refine stJ_q837l H18 hlt 0xc210 (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (H18 b).regs, show mpRegsI (v b) av 30 = r from hr30 b])
    (fun T19 h19 => h T19 T14 M17 W14 (fun b => ⟨e0 b, e1 b, e2 b⟩) (fun b => (h14 b).os) KM
      (fun b => (W17 b).mono_q837l sAB) (fun b => (h19 b).weak))


end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_Y
/-!
# q812 `__malloc_alloc_meta` (Brief R): a successful `mprotect(P, 4096, PROT_READ|PROT_WRITE)`

`mprotect_ok`: on a page-aligned, all-`protNone` page below `2^48` with `4096` bytes of budget,
`execMprotect` sets the page read-write, charges `4096`, and returns `0`.
Projections of `setPermNonFrozen` (`spnf_perm`, `spnf_vm`, `spnf_rd`), `wrote_spnf`, and the
wrapped memory (`wrap_mp`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem untag_lt' {a : BitVec 64} (h : a.toNat < 2 ^ 48) : untaggedAddr a = a := by
  unfold untaggedAddr
  have h55 : a.getLsbD 55 = false := by
    rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (by omega)
  rw [h55]
  simp only [Bool.false_eq_true, if_false]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem countPerm_none {m : Memory} {p : Option Perm → Bool} :
    ∀ {n : Nat} {a : BitVec 64}, (∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = false) →
      m.countPerm p a n = 0
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold Mem.countPerm
    rw [show p (m.perm a) = false by simpa using h 0 (by omega)]
    rw [countPerm_none (fun i hi => ?_)]
    · rfl
    have := h (i + 1) (by omega)
    rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

theorem allPerm_of' {m : Memory} {p : Option Perm → Bool} :
    ∀ (n : Nat) (addr : BitVec 64), (∀ i < n, p (m.perm (addr + BitVec.ofNat 64 i)) = true) →
      m.allPerm p addr n = true
  | 0, _, _ => by simp [Mem.allPerm]
  | n + 1, addr, h => by
    simp only [Mem.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of' n _ fun i hi => ?_⟩
    have := h (i + 1) (by omega)
    rw [BitVec.add_assoc, BitVec.ofNat_add, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      BitVec.add_comm (BitVec.ofNat 64 1)] at *
    simpa [BitVec.ofNat_add, Nat.add_comm] using this

theorem mprotect_ok (u : State) {P : BitVec 64} (h0 : u.regs.read 0#5 = P)
    (h1 : u.regs.read 1#5 = 4096#64) (h2 : u.regs.read 2#5 = 3#64) (hal : P.toNat % 4096 = 0)
    (hhi : P.toNat + 4096 ≤ 2 ^ 48)
    (hpn : ∀ i, i < 4096 → u.mem.perm (P + BitVec.ofNat 64 i) = some Perm.protNone)
    (hph : 4096 ≤ u.physMemAvail) :
    execMprotect u = (((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC := by
  have r0 : u.readReg64 Reg.x0 = P := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h0
  have r1 : u.readReg64 Reg.x1 = 4096#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h1
  have r2 : u.readReg64 Reg.x2 = 3#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h2
  have hu : untaggedAddr P = P := untag_lt' (by omega)
  have hfz : u.mem.allPerm (fun p => !p.frozen) P 4096 = true :=
    allPerm_of' 4096 P (fun i hi => by rw [hpn i hi]; rfl)
  have hmp : u.mem.allPerm (·.mapped) P 4096 = true :=
    allPerm_of' 4096 P (fun i hi => by rw [hpn i hi]; rfl)
  have hcr : u.mem.countRw P 4096 = 0 :=
    countPerm_none (fun i hi => by rw [hpn i hi]; rfl)
  have hP1 : P.toNat % PAGE_SIZE = 0 := hal
  have hP2 : P.toNat + 4096 < 2 ^ 64 := by omega
  have hph' : 4096 ≤ u.os.physMemAvail := hph
  unfold execMprotect
  simp only [r0, r1, r2, hu, show pageAlignUp (4096#64 : BitVec 64).toNat = 4096 from rfl, hfz, hmp,
    hcr, hP1]
  simp [MMAP_PROT_NONE, MMAP_PROT_RW, MMAP_PROT_RX, hP2, hhi, hph, hph', CpuState.physMemAvail, PAGE_SIZE]

theorem spnf_cells_neg {m : Memory} {P : BitVec 64} {n : Nat} {q : Perm} {a : BitVec 64}
    (h : ¬ (decide ((a - P).toNat < n) && (m.perm a).mapped && !(m.perm a).frozen) = true) :
    (m.setPermNonFrozen P n q).cells a = m.cells a := by
  unfold Mem.setPermNonFrozen; dsimp only; rw [if_neg h]

theorem wrote_spnf {A : BitVec 64 → Prop} {m m' : Memory} (W : Q772.Wrote A m m') (P : BitVec 64)
    (n : Nat) (q : Perm) : Q772.Wrote A (m.setPermNonFrozen P n q) (m'.setPermNonFrozen P n q) :=
  ⟨fun x => by rw [spnf_perm_q837l, spnf_perm_q837l, W.perm], fun x => by rw [spnf_vm_q837l, spnf_vm_q837l, W.vm],
    fun x hx => by rw [spnf_rd_q837l, spnf_rd_q837l, W.rd x hx]⟩

theorem wrap_mp (u : State) {P : BitVec 64} (n : Nat) (r : State)
    (hr : r.mem = u.mem.setPermNonFrozen P n Perm.rw) :
    (wrapSvcState u r).mem = u.mem.setPermNonFrozen P n Perm.rw := by
  show Mem.mk (fun a => if (u.mem.perm a).frozen then u.mem.cells a else r.mem.cells a) = _
  rw [hr]
  unfold Mem.setPermNonFrozen
  congr 1; funext a
  by_cases hf : (u.mem.perm a).frozen = true
  · simp [hf]
  · simp [hf]

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_Z
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `avail_meta_areas` branch to `0x100bdcc`

`rRun`: from `0x100bc10` with `ctx.avail_meta_area_count = W ≠ 0` and `ctx.avail_meta_areas = P`
(page-aligned, all `protNone`): the two pair stores of `x21`–`x24` (`rM1`), the page-size load,
`mprotect(P, 4096, PROT_READ|PROT_WRITE)` (`mprotectRunI`, `mprotect_ok`), on to `0x100bdcc` with
`x21 = P`, the memory `rM1` with the page read-write, and `4096` bytes charged (`mpOs`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sBc sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_csel_same (u : State) {x : BitVec 64} (h0 : u.regs.read 0#5 = x) (h3 : u.regs.read 3#5 = x) :
    execInstPure (.condSelect .W64 .CSEL (.gpr 24#5) (.gpr 0#5) (.gpr 3#5) .CS) u
      = { u with regs := u.regs.write 24 x, pc := u.pc + 4#64 } := by
  simp [execCondSelect, h0, h3]

theorem x_tstP (u : State) {P : BitVec 64} (h21 : u.regs.read 21#5 = P)
    (h0 : u.regs.read 0#5 = 0xfff#64) (hP : P &&& 0xfff#64 = 0#64) :
    ConditionHolds .NE
      (execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0) u).pstate = false ∧
    execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0) u
      = { u with pstate := (execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0)
          u).pstate, pc := u.pc + 4#64 } := by
  constructor
  · simp [execLogicalShift, h21, h0, hP]
  · simp [execLogicalShift]

theorem x_csincNE (u : State) (h : ConditionHolds .NE u.pstate = false) :
    execInstPure (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) u
      = { u with regs := u.regs.write 0 1#64, pc := u.pc + 4#64 } := by
  simp only [ConditionHolds] at h
  simp [execCondSelect, h]

theorem page_and {P : BitVec 64} (h : P.toNat % 4096 = 0) : P &&& 0xfffffffffffff000#64 = P := by
  apply BitVec.eq_of_toNat_eq; rw [Q812C.toNat_page]; omega

theorem page_low {P : BitVec 64} (h : P.toNat % 4096 = 0) : P &&& 0xfff#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp; omega

theorem rAv_A {P : BitVec 64} (h : P.toNat % 4096 = 0) : mpA (rAv P) = P := by
  unfold mpA rAv; simp only [if_true]; exact page_and h

theorem rAv_L {P : BitVec 64} (h : P.toNat % 4096 = 0) (hhi : P.toNat + 4096 ≤ 2 ^ 48) :
    mpL (rAv P) = 4096#64 := by
  unfold mpL
  rw [show rAv P 0#5 = P by simp [rAv], show rAv P 1#5 = 4096#64 by simp [rAv], page_and h]
  apply BitVec.eq_of_toNat_eq
  have e1 : (P + (0xfff#64 + 4096#64)).toNat = P.toNat + 0x1fff := by
    rw [show (0xfff#64 : BitVec 64) + 4096#64 = BitVec.ofNat 64 0x1fff by rfl,
      toNat_add_ofNat_q837l _ _ (by omega)]
  have e2 : ((P + (0xfff#64 + 4096#64)) &&& 0xfffffffffffff000#64).toNat = P.toNat + 4096 := by
    rw [Q812C.toNat_page, e1]; omega
  rw [BitVec.toNat_sub, e2]
  simp; omega

theorem rAv_2 (P : BitVec 64) : sxtwV (rAv P 2#5) = 3#64 := by
  simp only [rAv, show (2#5 : BitVec 5) ≠ 0#5 by decide, show (2#5 : BitVec 5) ≠ 1#5 by decide, if_false]
  unfold sxtwV; decide

theorem os_mp (u : State) {P : BitVec 64} :
    ((((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC).os = mpOs u.os := by
  simp [CpuState.setMem, CpuState.setPhysMemAvail, mpOs, CpuState.physMemAvail]

theorem mem_mp (u : State) {P : BitVec 64} :
    ((((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC).mem =
      u.mem.setPermNonFrozen P 4096 Perm.rw := by
  simp [CpuState.setMem, CpuState.setPhysMemAvail]

theorem reg0_mp (u : State) {P : BitVec 64} :
    ((((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC).regs.read 0 = 0#64 ∧
    ((((u.setMem (u.mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC).status = u.status := by
  simp [CpuState.setMem, CpuState.setPhysMemAvail, rd_wr]

section
variable {s : Bool → State}

theorem rRun {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B P W : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState} (hk : KernelOk k)
    (hS : ∀ b, SV (s b) (S b) 0x100bc10#64 B (m b) (v b) none (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x30 ≤ B.toNat)
    (hBo : B.toNat + 0x50 ≤ 2 ^ 64)
    (hfr : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (hW : ∀ b a, Win B 0x30 a → IsRw (m b) a)
    (hfi : ∀ y, Win B 0x30 y ∨ InRange B 0x50 y → ¬ InImage y)
    (h1 : ∀ b, v b 1#5 = 0x1011218#64)
    (hpg : ∀ b, U64At (m b) 0x1010fa8#64 4096#64)
    (u28 : ∀ b, U64At (m b) (mallocCtxAddr + 0x28#64) W) (hW0 : W ≠ 0#64)
    (u48 : ∀ b, U64At (m b) (mallocCtxAddr + 0x48#64) P)
    (hPal : P.toNat % 4096 = 0) (hPhi : P.toNat + 4096 ≤ 2 ^ 48)
    (hpn : ∀ b i, i < 4096 → (m b).perm (P + BitVec.ofNat 64 i) = some Perm.protNone)
    (hph : ∀ b, 4096 ≤ (O b).physMemAvail)
    (hD : ∀ a, Win B 0x30 a → ¬ InRange P 4096 a)
    (H : ∀ (T : Bool → State) (Mt : Bool → Memory) (v' : Bool → BitVec 5 → BitVec 64),
      (∀ b, Q772.Wrote (Win B 0x30) ((rM1 (m b) (v b) B).setPermNonFrozen P 4096 Perm.rw) (Mt b)) →
      (∀ b, v' b 20#5 = v b 20#5) → (∀ b, v' b 21#5 = P) →
      (∀ b (j : BitVec 5), 25 ≤ j.toNat → j ≠ 30#5 → v' b j = v b j) →
      (∀ b, SV (s b) (T b) 0x100bdcc#64 B (Mt b) (v' b) none (mpOs (O b))) → TR k s T Q) :
    TR k s S Q := by
  have hBn : ∀ o, o < 0x50 → (B + BitVec.ofNat 64 o).toNat = B.toNat + o := fun o ho =>
    toNat_add_ofNat_q837l _ _ (by omega)
  have e28 : B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 0x28 := by rw [BitVec.add_assoc]; rfl
  have e38 : B + 0x30#64 + 8#64 = B + BitVec.ofNat 64 0x38 := by rw [BitVec.add_assoc]; rfl
  have inB : ∀ o, o + 8 ≤ 0x50 → Q772.InSet (InRange B 0x50) (B + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by
      unfold InRange
      rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]; omega
  -- image words are off the frame
  have offF : ∀ (o : Nat), o + 8 ≤ 0x50 → ∀ x : BitVec 64,
      (∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) →
      ∀ i, i < 8 → ¬ InRange (B + BitVec.ofNat 64 o) 8 (x + BitVec.ofNat 64 i) :=
    fun o ho x hx i hi hr => hfi _ (Or.inr (by
      unfold InRange at hr ⊢; rw [hBn o (by omega)] at hr; omega)) (hx i hi)
  have pgI : ∀ i, i < 8 → InImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have ctxI : ∀ c0, c0 + 8 ≤ 0x3a0 → ∀ i, i < 8 →
      InImage (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := fun c0 hc i hi =>
    ctx_image_q837l (ctx_word_q837l c0 i (by omega))
  -- the four stores keep the image words
  have keep : ∀ b (x y : BitVec 64), (∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) →
      U64At (m b) x y → U64At (rM1 (m b) (v b) B) x y := fun b x y hx h => by
    unfold rM1
    refine u64_wa _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ ?_)))
      ?_ ?_ (u64_wa _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ ?_)) ?_ ?_
        (u64_wa _ (Q772.rwN_write64_q837l _ _ ?_) ?_ ?_ (u64_wa _ ?_ ?_ ?_ h)))
    · rw [e38]; exact hfr b 0x38 (by omega)
    · rw [e38, hBn 0x38 (by omega)]; omega
    · rw [e38]; exact offF 0x38 (by omega) x hx
    · exact hfr b 0x30 (by omega)
    · rw [hBn 0x30 (by omega)]; omega
    · exact offF 0x30 (by omega) x hx
    · rw [e28]; exact hfr b 0x28 (by omega)
    · rw [e28, hBn 0x28 (by omega)]; omega
    · rw [e28]; exact offF 0x28 (by omega) x hx
    · exact hfr b 0x20 (by omega)
    · rw [hBn 0x20 (by omega)]; omega
    · exact offF 0x20 (by omega) x hx
  have pg1 : ∀ b, U64At (rM1 (m b) (v b) B) 0x1010fa8#64 4096#64 := fun b => keep b _ _ pgI (hpg b)
  have c28 : ∀ b, U64At (rM1 (m b) (v b) B) (mallocCtxAddr + 0x28#64) W := fun b =>
    keep b _ _ (ctxI 0x28 (by omega)) (u28 b)
  have c48 : ∀ b, U64At (rM1 (m b) (v b) B) (mallocCtxAddr + 0x48#64) P := fun b =>
    keep b _ _ (ctxI 0x48 (by omega)) (u48 b)
  have WR : ∀ b, Q772.Wrote (InRange B 0x50) (m b) (rM1 (m b) (v b) B) := fun b => by
    unfold rM1
    refine (((Q772.Wrote.w64_q837l _ (inB 0x20 (by omega)) (hfr b 0x20 (by omega))).trans_q837l
      (Q772.Wrote.w64_q837l _ ?_ (Q772.rwN_write64_q837l _ _ ?_))).trans_q837l
      (Q772.Wrote.w64_q837l _ (inB 0x30 (by omega)) (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _
        (hfr b 0x30 (by omega)))))).trans_q837l
      (Q772.Wrote.w64_q837l _ ?_ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ ?_))))
    · rw [e28]; exact inB 0x28 (by omega)
    · rw [e28]; exact hfr b 0x28 (by omega)
    · rw [e38]; exact inB 0x38 (by omega)
    · rw [e38]; exact hfr b 0x38 (by omega)
  -- adrp x0, 0x1010000
  refine stR_q837l hS hlt 0xac10 (.adr true (.gpr 0#5) 0x5000#64) 0x100bc14#64 0 (fun _ => 0x1010000#64) rfl
    (fun b => by
      rw [x_adrp _ _ _ rfl, (hS b).pc,
        show (0x100bc10#64 &&& 0xfffffffffffff000#64) + 0x5000#64 = 0x1010000#64 by decide]
      rfl) (fun T hT => ?_)
  -- stp x21, x22, [sp, #0x20]
  refine stStp hT hlt hal 0xac14 21#5 22#5 0x20#64 0x100bc18#64 rfl (fun b => hfr b 0x20 (by omega))
    (fun b => by rw [e28]; exact hfr b 0x28 (by omega)) (fun T hT' => ?_)
  clear hT
  -- mov x3, #0x1000
  refine stR_q837l hT' hlt 0xac18 (.moveWide .W64 .MOVZ (.gpr 3#5) 0x1000#16 0) 0x100bc1c#64 3
    (fun _ => 4096#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- stp x23, x24, [sp, #0x30]
  refine stStp hT hlt hal 0xac1c 23#5 24#5 0x30#64 0x100bc20#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (hfr b 0x30 (by omega))))
    (fun b => by
      rw [e38]; exact Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (hfr b 0x38 (by omega))))
    (fun T hT' => ?_)
  clear hT
  have hM1 : ∀ b, ((((m b).write64 (B + 0x20#64) (upd (v b) 0#5 0x1010000#64 21#5)).write64
      (B + 0x20#64 + 8#64) (upd (v b) 0#5 0x1010000#64 22#5)).write64 (B + 0x30#64)
      (upd (upd (v b) 0#5 0x1010000#64) 3#5 4096#64 23#5)).write64 (B + 0x30#64 + 8#64)
      (upd (upd (v b) 0#5 0x1010000#64) 3#5 4096#64 24#5) = rM1 (m b) (v b) B := fun b => by
    simp [rM1]
  have hT1 := fun b => (hT' b).cast_q837l rfl rfl (hM1 b) (fun _ => rfl)
  clear hT'
  -- ldr x0, [x0, #0xfa8]
  refine sLd hT1 hlt 0xac20 .W64 .X64 0 (.Offset (.gpr 0#5) 0xfa8#64) 0x1010fa8#64
    (fun _ => 4096#64) rfl (fun b => by simp [(hT1 b).regs])
    (fun b => (Q812C.u64_read (pg1 b)).2) (fun b => by simp [(Q812C.u64_read (pg1 b)).1])
    (fun T hT => ?_)
  clear hT1
  -- ldr x2, [x1, #0x28]
  refine sLd hT hlt 0xac24 .W64 .X64 2 (.Offset (.gpr 1#5) 0x28#64) (mallocCtxAddr + 0x28#64)
    (fun _ => W) rfl (fun b => by simp [(hT b).regs, h1 b, mallocCtxAddr])
    (fun b => (Q812C.u64_read (c28 b)).2) (fun b => by simp [(Q812C.u64_read (c28 b)).1])
    (fun T hT' => ?_)
  clear hT
  -- cmp x0, x3
  refine stF hT' hlt 0xac28 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 3#5) .LSL 0)
    0x100bc2c#64 (fun _ => fsub64 4096#64 4096#64) rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, fsub64]) (fun T hT => ?_)
  clear hT'
  -- csel x24, x0, x3, cs
  refine stR_q837l hT hlt 0xac2c (.condSelect .W64 .CSEL (.gpr 24#5) (.gpr 0#5) (.gpr 3#5) .CS) 0x100bc30#64
    24 (fun _ => 4096#64) rfl
    (fun b => by
      rw [x_csel_same (x := 4096#64) _ (by simp [(hT b).regs]) (by simp [(hT b).regs]), (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  -- cbnz x2, 0x100bdb8
  refine stJ_q837l hT' hlt 0xac30 (.cbz .W64 true (.gpr 2#5) 0x188#64) 0x100bdb8#64 rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, hW0]) (fun T hT => ?_)
  clear hT'
  -- ldr x21, [x1, #0x48]
  refine sLd hT hlt 0xadb8 .W64 .X64 21 (.Offset (.gpr 1#5) 0x48#64) (mallocCtxAddr + 0x48#64)
    (fun _ => P) rfl (fun b => by simp [(hT b).regs, h1 b, mallocCtxAddr])
    (fun b => (Q812C.u64_read (c48 b)).2) (fun b => by simp [(Q812C.u64_read (c48 b)).1])
    (fun T hT' => ?_)
  clear hT
  -- sub x0, x24, #1
  refine stR_q837l hT' hlt 0xadbc (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 24#5) 1#12 false) 0x100bdc0#64 0
    (fun _ => 0xfff#64) rfl
    (fun b => by
      rw [x_subi _ _ _ _ rfl rfl, show (T b).regs.read 24#5 = 4096#64 by simp [(hT' b).regs],
        (hT' b).pc, show (4096#64 : BitVec 64) - BitVec.setWidth 64 1#12 = 0xfff#64 by decide]
      rfl) (fun T hT => ?_)
  clear hT'
  -- tst x21, x0
  have hX := fun b => x_tstP (T b) (P := P) (by simp [(hT b).regs]) (by simp [(hT b).regs])
    (page_low hPal)
  refine stF hT hlt 0xadc0 (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0) 0x100bdc4#64
    (fun b => (execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr 21#5) (.gpr 0#5) .LSL 0) (T b)).pstate)
    rfl (fun b => by rw [(hX b).2, (hT b).pc]; rfl) (fun T' hT' => ?_) (hi := fun e => by cases e)
  -- cset w0, eq
  refine stR_q837l hT' hlt 0xadc4 (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) 0x100bdc8#64 0
    (fun _ => 1#64) rfl
    (fun b => by rw [x_csincNE _ (by rw [(hT' b).fl _ rfl]; exact (hX b).1), (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  -- cbnz w0, 0x100bd50
  refine stJ_q837l hT hlt 0xadc8 (.cbz .W32 true (.gpr 0#5) 0xffffffffffffff88#64) 0x100bd50#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT' => ?_)
  clear hT
  -- mov x1, x24
  refine stR_q837l hT' hlt 0xad50 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 24#5) .LSL 0) 0x100bd54#64 1
    (fun _ => 4096#64) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T b).regs.read 24#5 = 4096#64 by simp [(hT' b).regs],
        (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- mov x0, x21
  refine stR_q837l hT hlt 0xad54 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0) 0x100bd58#64 0
    (fun _ => P) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T b).regs.read 21#5 = P by simp [(hT b).regs],
        (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- mov w2, #3
  refine stR_q837l hT' hlt 0xad58 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0003#16 0) 0x100bd5c#64 2
    (fun _ => 3#64) rfl (fun b => by rw [x_movz32 _ _ _ rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- bl mprotect
  refine stR_q837l hT hlt 0xad5c (.bl 0x1470#64) 0x100d1cc#64 30 (fun _ => 0x100bd60#64) rfl
    (fun b => by rw [x_bl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  have hpnM : ∀ b i, i < 4096 → (rM1 (m b) (v b) B).perm (P + BitVec.ofNat 64 i) = some Perm.protNone :=
    fun b i hi => by rw [(WR b).perm]; exact hpn b i hi
  refine mprotectRunI (av := rAv P) (r := 0x100bd60#64) hk hT'
    (fun b i hi => by rcases bv5_le2 i hi with rfl | rfl | rfl <;> simp [rAv])
    (fun b => by simp) hlt hal hB
    (fun i hi hw => hfi _ (Or.inl (win_mono (Nat.le_refl _) (by omega) hw)) (pgI i hi))
    (fun b a ha => (WR b).isRw_q837l (hW b a ha)) (fun b => (Q812C.u64_read (pg1 b)).1)
    (fun b => u64_rwN_q837l (pg1 b))
    (fun b u e0 e1 e2 e8 Wu Ou Su => by
      rw [mprotect_ok u (P := P) (e0.trans (rAv_A hPal)) (e1.trans (rAv_L hPal hPhi))
        (e2.trans (rAv_2 P)) hPal hPhi (fun i hi => by rw [Wu.perm]; exact hpnM b i hi)
        (by show 4096 ≤ u.os.physMemAvail; rw [Ou]; exact hph b)]
      exact ⟨(reg0_mp u).1, (reg0_mp u).2.trans Su⟩)
    (fun a ha hl => by
      rw [rAv_A hPal, untag_lt' (by omega), rAv_L hPal hPhi,
        show pageAlignUp (4096#64 : BitVec 64).toNat = 4096 from rfl, BitVec.toNat_sub] at hl
      refine hD a ha ?_
      unfold InRange
      have := a.isLt
      omega)
    (fun T U M WU RU OU KM WM hT => ?_)
  have KE : ∀ b, k (U b) = ((((U b).setMem ((U b).mem.setPermNonFrozen P 4096 Perm.rw)).setPhysMemAvail
      ((U b).physMemAvail - 4096)).writeReg64 Reg.x0 0#64).advancePC := fun b => by
    obtain ⟨e0, e1, e2⟩ := RU b
    rw [KM b, mprotect_ok (U b) (P := P) (e0.trans (rAv_A hPal)) (e1.trans (rAv_L hPal hPhi))
      (e2.trans (rAv_2 P)) hPal hPhi (fun i hi => by rw [(WU b).perm]; exact hpnM b i hi)
      (by show 4096 ≤ (U b).os.physMemAvail; rw [OU b]; exact hph b)]
  have Mm : ∀ b, (wrapSvcState (U b) (k (U b))).mem = (U b).mem.setPermNonFrozen P 4096 Perm.rw :=
    fun b => wrap_mp (U b) 4096 _ (by rw [KE b]; exact mem_mp _)
  have Os : ∀ b, (k (U b)).os = mpOs (O b) := fun b => by rw [KE b, os_mp, OU b]
  have Wt : ∀ b, Q772.Wrote (Win B 0x30) ((rM1 (m b) (v b) B).setPermNonFrozen P 4096 Perm.rw) (M b) :=
    fun b => (wrote_spnf (WU b) P 4096 Perm.rw).trans_q837l (by rw [← Mm b]; exact WM b)
  have hT2 : ∀ b, SV (s b) (T b) 0x100bd60#64 B (M b) (mpRegsI _ (rAv P)) none (mpOs (O b)) :=
    fun b => Os b ▸ hT b
  -- cbz w0, 0x100bdcc
  refine stJ_q837l hT2 hlt 0xad60 (.cbz .W32 false (.gpr 0#5) 0x6c#64) 0x100bdcc#64 rfl
    (fun b => by simp [(hT2 b).regs, (hT2 b).pc, mpRegsI]) (fun T' hT3 => ?_)
  refine H T' M _ Wt (fun b => by simp [mpRegsI]) (fun b => by simp [mpRegsI])
    (fun b j hj h30 => ?_) hT3
  have hne : ∀ c : BitVec 5, c.toNat < 25 → j ≠ c := fun c hc e => by subst e; omega
  simp [mpRegsI, hne 0#5 (by decide), hne 1#5 (by decide), hne 2#5 (by decide), hne 3#5 (by decide),
    hne 4#5 (by decide), hne 8#5 (by decide), hne 21#5 (by decide), hne 24#5 (by decide), h30]

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZA
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `avail_meta_areas` branch

`isRw_of_lazy`, `bytes_tr` (bytes kept through equal permissions, metadata and contents),
`pg_bytes` (the page-size word `libc.page_size = 4096` from `readLe`), `rM1_rd` and `rM1_wrote`
(the two pair stores of `x21`–`x24`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem bytes_tr {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (hP : ∀ x, IsRw m x → m'.perm x = m.perm x) (hV : ∀ x, m'.vmMeta x = m.vmMeta x)
    (hR : ∀ i, i < bs.length → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i))
    (h : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨Q772.isRw_congr_q837l ⟨hP _ (h i hi).1, hV _⟩ (h i hi).1, (hR i hi).trans (h i hi).2⟩

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZC
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch

`nimg_page`: a page-aligned unmapped range misses the image (every image page has a mapped byte).
`mz_*`: the memory of a `PROT_NONE` anonymous mapping over unmapped bytes. `wrap_eq`: the wrapped
`svc` memory when frozen cells are kept. `mpTail`: `0x100bdc8` (`cbnz w0`) through
`mprotect(P, 4096, PROT_READ|PROT_WRITE)` to `0x100bdcc`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The wrapped `svc` memory is the raw one when the raw call keeps every frozen cell. -/
theorem wrap_eq (u r : State) (h : ∀ a, (u.mem.perm a).frozen = true → r.mem.cells a = u.mem.cells a) :
    (wrapSvcState u r).mem = r.mem := by
  show Mem.mk (fun a => if (u.mem.perm a).frozen then u.mem.cells a else r.mem.cells a) = _
  cases hm : r.mem with
  | mk f =>
    congr 1; funext a
    by_cases hf : (u.mem.perm a).frozen = true
    · rw [if_pos hf, ← h a hf, hm]
    · rw [if_neg hf]

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZD
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `mmap` branch, `0x100bc70` to `0x100bdcc`

`mRun`: `mmap(0, 4096 << (shift + 1), PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)` through the
wrapper (`mmapRunI`), the failure check (not taken), `ctx.avail_meta_area_count = (2 << shift) - 1`,
`ctx.meta_alloc_shift = shift + 1`, `ctx.avail_meta_areas = x + 4096`, then `mpTail` (the
`mprotect` of the page `x + 4096`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sBc sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_movn4' (u : State) :
    execInstPure (.moveWide .W32 .MOVN (.gpr 4#5) 0x0000#16 0) u
      = { u with regs := u.regs.write 4#5 0xffffffff#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem x_madd (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr m) .xzr) u
      = { u with regs := u.regs.write d (u.regs.read n * u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execDataProc3, hd, hn, hm]

theorem c_eq_cmn1' (x : BitVec 64) (h : x ≠ 0xffffffffffffffff#64) :
    ConditionHolds .EQ (AddWithCarry64 x 1#64 false).2 = false := by
  have e : (AddWithCarry64 x 1#64 false).2.z = ((AddWithCarry64 x 1#64 false).1 == 0#64) := rfl
  simp only [ConditionHolds, e, Q812W2.addWC_add]
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h'; apply h; bv_omega

theorem x_bcEqN (u : State) (off : BitVec 64) (h : u.pstate.z = false) :
    execInstPure (.bCond .EQ off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, h, CpuState.advancePC]

theorem bv5_le5 (i : BitVec 5) (h : i.toNat ≤ 5) :
    i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 := by
  have h : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 := by
    omega
  rcases h with h | h | h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))))

/-! ## Memory of the mapping -/

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZE
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's prefix with `avail_meta_areas = 0`

`rM1_u64`: the pair stores keep the image words. `pRun`: `0x100bc10` to `0x100bc34` when
`ctx.avail_meta_area_count = 0` (`cbnz x2` not taken). `mDirect`: `0x100bc34` with
`ctx.brk = -1` (`ldr x21`, `cmn x21, #1`, `b.eq`) to `0x100bc70`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sBc sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_cmn21 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 21#5) 1#12 false) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 21#5) 1#64 false).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]

theorem x_bcEqT (u : State) (off : BitVec 64) (h : u.pstate.z = true) :
    execInstPure (.bCond .EQ off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, h, CpuState.setPC]

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZF
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch's `TailH`

`bytes_tr'` (bytes kept with permissions and metadata kept on the read-write bytes),
`u64_same`, `ctxW_cases`, `inR_sub` / `sub_inR` (ranges against `(a - x).toNat`), `getElem_snoc`,
`mArgs` (the new page and reservation of the branch).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem bytes_tr' {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (hP : ∀ x, IsRw m x → m'.perm x = m.perm x) (hV : ∀ x, IsRw m x → m'.vmMeta x = m.vmMeta x)
    (hR : ∀ i, i < bs.length → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i))
    (h : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨Q772.isRw_congr_q837l ⟨hP _ (h i hi).1, hV _ (h i hi).1⟩ (h i hi).1, (hR i hi).trans (h i hi).2⟩

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZI
/-!
# q812 `__malloc_alloc_meta` (Brief R): `brk` by one page from an aligned break

`brk_ok` / `brk_fail`: `execBrk` with `x0 = C + 4096`, `brk = C` page-aligned (grow by one page):
success maps `[C, C + 4096)` zero-filled read-write, charges a page and returns `C + 4096`; failure
returns `C` and changes nothing else. `mapZero_frozen`, `svKB` (the `svc` step for `brk`, whose
recorded arguments are `x0` and the result).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem brk_pre (u : State) {C : BitVec 64} (h0 : u.regs.read 0#5 = C + 4096#64)
    (hbs : u.brkStart.toNat ≤ C.toNat) (hal : C.toNat % 4096 = 0) (hC : C.toNat + 4096 < 2 ^ 64) :
    u.readReg64 Reg.x0 = C + 4096#64 ∧ ((C + 4096#64 == 0#64) || (C + 4096#64).ult u.brkStart) = false ∧
      pageAlignUp (C + 4096#64).toNat = C.toNat + 4096 ∧ pageAlignUp C.toNat = C.toNat := by
  have eA : (C + 4096#64).toNat = C.toNat + 4096 := toNat_add_ofNat_q837l C 4096 (by omega)
  refine ⟨(Q812Sv.readReg64_gpr _ _ (by decide)).trans h0, ?_, ?_, ?_⟩
  · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, BitVec.ult, decide_eq_false_iff_not]
    refine ⟨fun h => ?_, ?_⟩
    · have := congrArg BitVec.toNat h; rw [eA] at this; simp at this
    · rw [eA]; omega
  · rw [eA]; unfold pageAlignUp PAGE_SIZE; omega
  · unfold pageAlignUp PAGE_SIZE; omega

theorem brk_fail (u : State) {C : BitVec 64} (h0 : u.regs.read 0#5 = C + 4096#64)
    (hb : u.brk = C) (hbs : u.brkStart.toNat ≤ C.toNat) (hal : C.toNat % 4096 = 0)
    (hC : C.toNat + 4096 < 2 ^ 64)
    (hF : C.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT →
      u.mem.canMap C (4096 + BRK_GUARD_GAP) = false) :
    execBrk u = (u.writeReg64 Reg.x0 C).advancePC := by
  obtain ⟨r0, hz, p1, p2⟩ := brk_pre u h0 hbs hal hC
  have eC : BitVec.ofNat 64 C.toNat = C := by simp
  have n1 : (C.toNat + 4096 == C.toNat) = false := by simp
  have n2 : ¬ C.toNat + 4096 < C.toNat := by omega
  have n3 : C.toNat + 4096 - C.toNat = 4096 := by omega
  unfold execBrk
  simp only [r0, hz, hb, p1, p2, eC, n1, n2, n3, if_false, Bool.false_eq_true]
  by_cases hG : C.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT
  · rw [hF hG]; simp
  · simp [hG]

theorem brk_ok (u : State) {C : BitVec 64} (h0 : u.regs.read 0#5 = C + 4096#64)
    (hb : u.brk = C) (hbs : u.brkStart.toNat ≤ C.toNat) (hal : C.toNat % 4096 = 0)
    (hC : C.toNat + 4096 < 2 ^ 64)
    (hG : C.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT)
    (hcm : u.mem.canMap C (4096 + BRK_GUARD_GAP) = true) (hph : 4096 ≤ u.physMemAvail) :
    execBrk u = ((((u.setBrk (C + 4096#64)).setMem (u.mem.mapZero C 4096)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 (C + 4096#64)).advancePC := by
  obtain ⟨r0, hz, p1, p2⟩ := brk_pre u h0 hbs hal hC
  have eC : BitVec.ofNat 64 C.toNat = C := by simp
  have n1 : (C.toNat + 4096 == C.toNat) = false := by simp
  have n2 : ¬ C.toNat + 4096 < C.toNat := by omega
  have n3 : C.toNat + 4096 - C.toNat = 4096 := by omega
  unfold execBrk
  simp only [r0, hz, hb, p1, p2, eC, n1, n2, n3, if_false, Bool.false_eq_true]
  simp [hG, hcm, hph]

theorem mapZero_frozen {m : Memory} {x a : BitVec 64} {n : Nat} (h : (m.perm a).frozen = true) :
    (m.mapZero x n).cells a = m.cells a := by
  unfold Mem.mapZero; dsimp only
  rw [if_neg]
  intro hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  cases hp : m.perm a with
  | none => rw [hp] at h; cases h
  | some q => rw [hp] at hc; simp at hc

theorem svcArgs214 (u u' : State) :
    Q812Sv.svcArgs u u' 214#64 = [u.regs.read 0, u'.regs.read 0] := by
  unfold Q812Sv.svcArgs; simp

theorem svKB {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hsp : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (x : BitVec 64)
    (hdec : decode (Q772.word o) = some (.system false 0#16))
    (hnr : ∀ b, v b 8 = 214#64)
    (harg : v false 0 = v true 0)
    (hkr : ∀ b, KRet (S b) (k (S b))) (hx : ∀ b, (k (S b)).regs.read 0 = x)
    (hrun : ∀ b, (k (S b)).status = .Running)
    (h : ∀ T : Bool → State, (∀ b, T b = wrapSvcState (S b) (k (S b))) →
      (∀ b, SV (E b) (T b) (X + 4#64) SP (wrapSvcState (S b) (k (S b))).mem (upd (v b) 0 x) (ps b)
        (k (S b)).os) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) =
      [.svcObs 214#64 (Q812Sv.svcArgs (S false) (wrapSvcState (S false) (k (S false))) 214#64)] := by
    intro b
    rw [eff_regOnly' _ _ 214#64 (by rw [(hS b).regs]; exact hnr b)
      (Or.inl rfl) (by rw [Q812Sv.wrap_status]; exact hrun b)]
    cases b
    · rfl
    · have e : ∀ b, (wrapSvcState (S b) (k (S b))).regs.read 0 = x := fun b => hx b
      rw [svcArgs214, svcArgs214, e, e]
      simp only [(hS false).regs, (hS true).regs, harg]
  refine Q812CI.stSvcI X o _ hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hsp b) he (Q812Sv.clean_svcObs _ _)
    (h _ (fun _ => rfl) (fun b => ?_)) ha ho h4 hpv
  have H := hS b
  have R := kret_svcRet (hkr b)
  exact ⟨by rw [R.pc, H.pc], by rw [R.sp, H.sp], rfl, fun j => by
      by_cases hj : j = 0#5
      · subst hj; show (k (S b)).regs.read 0 = _; rw [hx b]; rfl
      · rw [R.regs j hj, H.regs j]; unfold upd; exact (if_neg hj).symm,
    fun p hp => by rw [R.pstate]; exact H.fl p hp, by rw [R.vregs]; exact H.vregs,
    by rw [R.status]; exact H.status, by rw [R.dit]; exact H.dit, by rw [R.tp]; exact H.tp,
    by rw [R.fpsr]; exact H.fpsr, by rw [R.excl]; exact H.excl, rfl,
    Q812R3S.code_wrap (by rw [H.mem]; exact H.code)⟩


end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZJ
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `brk` branch with `ctx.brk = C ∉ {0, -1}`

`b2Run`: from `0x100bc34` (`ldr x21, [x1, #0x398]` = `C`, `cmn`/`b.eq` and `cbz` not taken,
`x22 = C + 4096`, `brk(x22)`, `cmp x22, x0`, `b.eq`):
* success (`HS`): at `0x100bd28` with `[C, C + 4096)` mapped zero-filled read-write (`mapZero`), the
  break `C + 4096` and a page charged (`brkOs`);
* failure (`HF`): `x0 = ctx`, `x2 = -1`, `ldr x1, [x0, #0x28]` (= 0), `str x2, [x0, #0x398]`,
  `cbnz x1` not taken, at `0x100bc70` with `ctx.brk = -1`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sBc sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem bo_parts (u : State) (C : BitVec 64) :
    let r := ((((u.setBrk (C + 4096#64)).setMem (u.mem.mapZero C 4096)).setPhysMemAvail
      (u.physMemAvail - 4096)).writeReg64 Reg.x0 (C + 4096#64)).advancePC
    r.os = brkOs u.os C ∧ r.mem = u.mem.mapZero C 4096 ∧ r.regs.read 0 = C + 4096#64 ∧
      r.status = u.status := by
  simp [CpuState.setMem, CpuState.setPhysMemAvail, CpuState.setBrk, brkOs, CpuState.physMemAvail, rd_wr]

theorem bf_parts (u : State) (C : BitVec 64) :
    let r := (u.writeReg64 Reg.x0 C).advancePC
    r.os = u.os ∧ r.mem = u.mem ∧ r.regs.read 0 = C ∧ r.status = u.status := by
  simp [rd_wr]

theorem brk_zero (u : State) (h0 : u.regs.read 0#5 = 0#64) :
    execBrk u = (u.writeReg64 Reg.x0 u.brk).advancePC := by
  have r0 : u.readReg64 Reg.x0 = 0#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h0
  unfold execBrk; simp [r0, h0]

theorem x_movnX2 (u : State) :
    execInstPure (.moveWide .W64 .MOVN (.gpr 2#5) 0x0000#16 0) u
      = { u with regs := u.regs.write 2#5 0xffffffffffffffff#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

section
variable {s : Bool → State}

theorem b2Run {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    {O : Bool → LinuxOsState} {C : BitVec 64} (hk : KernelOk k)
    (hS : ∀ b, SV (s b) (S b) 0x100bc34#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (h1 : ∀ b, v b 1#5 = 0x1011218#64)
    (h20 : ∀ b, v b 20#5 = 0x1011000#64) (h24 : ∀ b, v b 24#5 = 4096#64)
    (u398 : ∀ b, U64At (m b) (mallocCtxAddr + 0x398#64) C)
    (u28 : ∀ b, U64At (m b) (mallocCtxAddr + 0x28#64) 0#64)
    (hC0 : C ≠ 0#64) (hCm : C ≠ 0xffffffffffffffff#64)
    (hb : ∀ b, (O b).brk = C) (hbs : ∀ b, (O b).brkStart.toNat ≤ C.toNat)
    (hal : C.toNat % 4096 = 0)
    (hph : ∀ b, 4096 ≤ (O b).physMemAvail)
    (hpe : ∀ a, (m false).perm a = (m true).perm a)
    (HF : ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bc70#64 B
        ((m b).write64 (mallocCtxAddr + 0x398#64) 0xffffffffffffffff#64)
        (upd (upd (upd (upd (b2V (v b) C) 0#5 C) 0#5 0x1011218#64) 2#5 0xffffffffffffffff#64) 1#5 0#64)
        (some (fsub64 (C + 4096#64) C)) (O b)) → TR k s T Q)
    (HS : C.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT →
      (m false).canMap C (4096 + BRK_GUARD_GAP) = true →
      ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100bd28#64 B ((m b).mapZero C 4096)
        (b2V (v b) C) (some (fsub64 (C + 4096#64) (C + 4096#64))) (brkOs (O b) C)) → TR k s T Q) :
    TR k s S Q := by
  -- ldr x21, [x1, #0x398]
  refine sLd hS hlt 0xac34 .W64 .X64 21 (.Offset (.gpr 1#5) 0x398#64) (mallocCtxAddr + 0x398#64)
    (fun _ => C) rfl (fun b => by simp [(hS b).regs, h1 b, mallocCtxAddr])
    (fun b => (Q812C.u64_read (u398 b)).2) (fun b => by simp [(Q812C.u64_read (u398 b)).1])
    (fun T hT => ?_)
  -- cmn x21, #1
  refine stF hT hlt 0xac38 (.addSubImm .W64 .ADDS .xzr (.gpr 21#5) 0x001#12 false) 0x100bc3c#64
    (fun _ => (AddWithCarry64 C 1#64 false).2) rfl
    (fun b => by rw [x_cmn21, (hT b).regs, (hT b).pc]; simp)
    (fun T hT' => ?_) (hi := fun e => by cases e)
  clear hT
  -- b.eq (not taken)
  refine stJ_q837l hT' hlt 0xac3c (.bCond .EQ 0x34#64) 0x100bc40#64 rfl
    (fun b => by
      rw [x_bcEqN _ _ (by
        rw [(hT' b).fl _ rfl]; have := c_eq_cmn1' C hCm; simpa [ConditionHolds] using this),
        (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  -- cbz x21 (not taken)
  refine stJ_q837l hT hlt 0xac40 (.cbz .W64 false (.gpr 21#5) 0x94#64) 0x100bc44#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, hC0]) (fun T hT' => ?_)
  clear hT
  -- add x22, x21, x24
  refine stR_q837l hT' hlt 0xac44 (.addSubShift .W64 .ADD (.gpr 22#5) (.gpr 21#5) (.gpr 24#5) .LSL 0)
    0x100bc48#64 22 (fun _ => C + 4096#64) rfl
    (fun b => by rw [x_addr _ _ _ _ rfl rfl rfl, (hT' b).pc]; simp [(hT' b).regs, h24 b])
    (fun T hT => ?_)
  clear hT'
  -- mov x8, #0xd6
  refine stR_q837l hT hlt 0xac48 (.moveWide .W64 .MOVZ (.gpr 8#5) 0xd6#16 0) 0x100bc4c#64 8
    (fun _ => 214#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- mov x0, x22
  refine stR_q837l hT' hlt 0xac4c (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 22#5) .LSL 0) 0x100bc50#64 0
    (fun _ => C + 4096#64) rfl
    (fun b => by simp [execLogicalShift, (hT' b).regs, (hT' b).pc]) (fun T hT => ?_)
  clear hT'
  have hT2 := fun b => (hT b).cast_q837l (v' := b2V (v b) C) rfl rfl rfl (fun _ => rfl)
  clear hT
  have r0 : ∀ b, (T b).regs.read 0#5 = C + 4096#64 := fun b => by rw [(hT2 b).regs]; simp [b2V]
  have r8 : ∀ b, (T b).regs.read 8#5 = 214#64 := fun b => by rw [(hT2 b).regs]; simp [b2V]
  have hkb : ∀ b, k (T b) = execBrk (T b) := fun b => k_brk hk _ (r8 b)
  have hbT : ∀ b, (T b).brk = C := fun b => by
    show (T b).os.brk = C; rw [(hT2 b).os]; exact hb b
  have hbsT : ∀ b, (T b).brkStart.toNat ≤ C.toNat := fun b => by
    show (T b).os.brkStart.toNat ≤ C.toNat; rw [(hT2 b).os]; exact hbs b
  have hphT : ∀ b, 4096 ≤ (T b).physMemAvail := fun b => by
    show 4096 ≤ (T b).os.physMemAvail; rw [(hT2 b).os]; exact hph b
  by_cases hG : C.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT ∧
      (m false).canMap C (4096 + BRK_GUARD_GAP) = true
  · have hC : C.toNat + 4096 < 2 ^ 64 := by
      have := hG.1
      have e1 : BRK_GUARD_GAP = 1048576 := rfl
      have e2 : USER_VA_LIMIT = 2 ^ 48 := rfl
      omega
    have hcm : ∀ b, (T b).mem.canMap C (4096 + BRK_GUARD_GAP) = true := fun b => by
      rw [(hT2 b).mem]
      cases b
      · exact hG.2
      · show (m true).allPerm _ C _ = true
        rw [← allPerm_congr_q837l (fun a => hpe a)]; exact hG.2
    have hkS : ∀ b, k (T b) = (((((T b).setBrk (C + 4096#64)).setMem ((T b).mem.mapZero C 4096)).setPhysMemAvail
        ((T b).physMemAvail - 4096)).writeReg64 Reg.x0 (C + 4096#64)).advancePC := fun b => by
      rw [hkb b]; exact brk_ok _ (r0 b) (hbT b) (hbsT b) hal hC hG.1 (hcm b) (hphT b)
    refine svKB hT2 hlt 0xac50 (C + 4096#64) rfl (fun b => by simp [b2V]) (by simp [b2V])
      (fun b => by
        rw [hkb b]; exact brk_ret _ (by rw [← hkb b, hkS b, (bo_parts _ _).2.2.2]; exact (hT2 b).status))
      (fun b => by rw [hkS b]; exact (bo_parts _ _).2.2.1)
      (fun b => by rw [hkS b, (bo_parts _ _).2.2.2]; exact (hT2 b).status) (fun T' _ hT' => ?_)
    have Mm : ∀ b, (wrapSvcState (T b) (k (T b))).mem = (m b).mapZero C 4096 := fun b => by
      rw [wrap_eq _ _ (fun a ha => by rw [hkS b, (bo_parts _ _).2.1]; exact mapZero_frozen ha),
        hkS b, (bo_parts _ _).2.1, (hT2 b).mem]
    have Os : ∀ b, (k (T b)).os = brkOs (O b) C := fun b => by
      rw [hkS b, (bo_parts _ _).1, (hT2 b).os]
    have hT3 : ∀ b, SV (s b) (T' b) 0x100bc54#64 B ((m b).mapZero C 4096) (upd (b2V (v b) C) 0 (C + 4096#64))
        (some (AddWithCarry64 C 1#64 false).2) (brkOs (O b) C) := fun b => by
      have := hT' b; rw [Mm b, Os b] at this; exact this
    clear hT'
    -- cmp x22, x0
    refine stF hT3 hlt 0xac54 (.addSubShift .W64 .SUBS .xzr (.gpr 22#5) (.gpr 0#5) .LSL 0)
      0x100bc58#64 (fun _ => fsub64 (C + 4096#64) (C + 4096#64)) rfl
      (fun b => by simp [(hT3 b).regs, (hT3 b).pc, fsub64, b2V]) (fun T hT => ?_)
    clear hT3
    -- b.eq 0x100bd28 (taken)
    refine stJ_q837l hT hlt 0xac58 (.bCond .EQ 0xd0#64) 0x100bd28#64 rfl
      (fun b => by
        rw [x_bcEqT _ _ (by rw [(hT b).fl _ rfl, Q812C.fsub64_z]; simp), (hT b).pc]; rfl)
      (fun T' hT' => ?_)
    refine HS hG.1 hG.2 T' (fun b => (hT' b).cast_q837l rfl rfl rfl (fun j => ?_))
    unfold b2V upd
    by_cases hj : j = 0#5 <;> simp [hj]
  · have hF : ∀ b, C.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT →
        (T b).mem.canMap C (4096 + BRK_GUARD_GAP) = false := fun b hg => by
      rw [(hT2 b).mem]
      have h' : (m false).canMap C (4096 + BRK_GUARD_GAP) = false := by
        cases h'' : (m false).canMap C (4096 + BRK_GUARD_GAP)
        · rfl
        · exact absurd ⟨hg, h''⟩ hG
      cases b
      · exact h'
      · show (m true).allPerm _ C _ = false
        rw [← allPerm_congr_q837l (fun a => hpe a)]; exact h'
    have hkF : ∀ b, k (T b) = ((T b).writeReg64 Reg.x0 C).advancePC := fun b => by
      rw [hkb b]
      by_cases hC : C.toNat + 4096 < 2 ^ 64
      · exact brk_fail _ (r0 b) (hbT b) (hbsT b) hal hC (hF b)
      · have e0 : C + 4096#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; have := C.isLt; simp; omega
        rw [← hbT b]
        exact brk_zero _ ((r0 b).trans e0)
    refine svKB hT2 hlt 0xac50 C rfl (fun b => by simp [b2V]) (by simp [b2V])
      (fun b => by
        rw [hkb b]; exact brk_ret _ (by rw [← hkb b, hkF b, (bf_parts _ _).2.2.2]; exact (hT2 b).status))
      (fun b => by rw [hkF b]; exact (bf_parts _ _).2.2.1)
      (fun b => by rw [hkF b, (bf_parts _ _).2.2.2]; exact (hT2 b).status) (fun T' _ hT' => ?_)
    have Mm : ∀ b, (wrapSvcState (T b) (k (T b))).mem = m b := fun b => by
      rw [wrap_eq _ _ (fun a ha => by rw [hkF b, (bf_parts _ _).2.1]), hkF b, (bf_parts _ _).2.1,
        (hT2 b).mem]
    have Os : ∀ b, (k (T b)).os = O b := fun b => by
      rw [hkF b, (bf_parts _ _).1, (hT2 b).os]
    have hT3 : ∀ b, SV (s b) (T' b) 0x100bc54#64 B (m b) (upd (b2V (v b) C) 0 C)
        (some (AddWithCarry64 C 1#64 false).2) (O b) := fun b => by
      have := hT' b; rw [Mm b, Os b] at this; exact this
    clear hT'
    -- cmp x22, x0
    refine stF hT3 hlt 0xac54 (.addSubShift .W64 .SUBS .xzr (.gpr 22#5) (.gpr 0#5) .LSL 0)
      0x100bc58#64 (fun _ => fsub64 (C + 4096#64) C) rfl
      (fun b => by simp [(hT3 b).regs, (hT3 b).pc, fsub64, b2V]) (fun T hT => ?_)
    clear hT3
    have hne : ¬ (C + 4096#64 = C) := by
      intro h; have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_add] at h1; have h2 := C.isLt; simp at h1; omega
    -- b.eq (not taken)
    refine stJ_q837l hT hlt 0xac58 (.bCond .EQ 0xd0#64) 0x100bc5c#64 rfl
      (fun b => by
        rw [x_bcEqN _ _ (by rw [(hT b).fl _ rfl, Q812C.fsub64_z]; exact decide_eq_false hne), (hT b).pc]; rfl)
      (fun T hT' => ?_)
    clear hT
    -- add x0, x20, #0x218
    refine stR_q837l hT' hlt 0xac5c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 0x218#12 false) 0x100bc60#64
      0 (fun _ => 0x1011218#64) rfl
      (fun b => by
        rw [x_addi_q837l _ _ _ _ rfl rfl, (hT' b).pc]; simp [(hT' b).regs, b2V, h20 b])
      (fun T hT => ?_)
    clear hT'
    -- mov x2, #-1
    refine stR_q837l hT hlt 0xac60 (.moveWide .W64 .MOVN (.gpr 2#5) 0x0000#16 0) 0x100bc64#64 2
      (fun _ => 0xffffffffffffffff#64) rfl (fun b => by rw [x_movnX2, (hT b).pc]; rfl) (fun T hT' => ?_)
    clear hT
    -- ldr x1, [x0, #0x28]
    refine sLd hT' hlt 0xac64 .W64 .X64 1 (.Offset (.gpr 0#5) 0x28#64) (mallocCtxAddr + 0x28#64)
      (fun _ => 0#64) rfl (fun b => by simp [(hT' b).regs, mallocCtxAddr])
      (fun b => (Q812C.u64_read (u28 b)).2) (fun b => by simp [(Q812C.u64_read (u28 b)).1])
      (fun T hT => ?_)
    clear hT'
    -- str x2, [x0, #0x398]
    have q398 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x398#64) 8 := fun b => u64_rwN_q837l (u398 b)
    refine sSt_q837l hT hlt 0xac68 .X64 (.gpr 2#5) (.Offset (.gpr 0#5) 0x398#64) (mallocCtxAddr + 0x398#64)
      (fun _ => 0xffffffffffffffff#64) rfl (fun b => by simp [(hT b).regs, mallocCtxAddr]) q398
      (fun b => by simp [(hT b).regs])
      (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT b).code (q398 b))
      (fun T hT' => ?_)
    clear hT
    -- cbnz x1 (not taken)
    refine stJ_q837l hT' hlt 0xac6c (.cbz .W64 true (.gpr 1#5) 0xd0#64) 0x100bc70#64 rfl
      (fun b => by simp [(hT' b).regs, (hT' b).pc]) (fun T hT => ?_)
    exact HF T (fun b => (hT b).cast_q837l rfl rfl (by simp only [Mem.writeSized]) (fun _ => rfl))

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZN
/-!
# q812 `__malloc_alloc_meta` (Brief R): musl's `mmap` with `MAP_FIXED`

`mmapFxRun`: musl's `mmap` (`0x100d114`) with `flags = MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED`,
`prot = PROT_NONE` and `len = 4096` at a page-aligned `A` without frozen bytes: the fixed branch
(`tbnz w19, #4` taken) saves `x1`, `x5`, calls `__vm_wait` (with `vmlock` zero), reloads them and
joins the common path; the kernel's deterministic `MAP_FIXED` result is `A`. The memory after the
call is `mzM (unmapNonFrozen A 4096) A 4096` with the 96 bytes below the entry stack pointer
written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CI (mmRegsI svKI)

theorem x_tbnz4T (u : State) (t : BitVec 5) (ht : (t == 31#5) = false)
    (h : (u.regs.read t).getLsbD 4 = true) (off : BitVec 64) :
    execInstPure (.tbz .W32 true (.gpr t) 4 off) u = { u with pc := u.pc + off } := by
  have h' : ((u.regs.read t).getLsbD 4 == true) = true := by rw [h]; rfl
  simp only [execInstPure, CpuState.readReg64, ht, Bool.false_eq_true, if_false, h', if_true,
    CpuState.setPC]

theorem fx_k {k : State → State} (hk : KernelOk k) (u : State) {A : BitVec 64}
    (h0 : u.regs.read 0#5 = A) (h1 : u.regs.read 1#5 = 4096#64) (h2 : u.regs.read 2#5 = 0#64)
    (h3 : u.regs.read 3#5 = 0x32#64) (h5 : u.regs.read 5#5 = 0#64) (h8 : u.regs.read 8#5 = 222#64)
    (hal : A.toNat % 4096 = 0) (hlo : 65536 ≤ A.toNat) (hhi : A.toNat + 4096 ≤ 2 ^ 48)
    (hnf : u.mem.allPerm (fun p => !p.frozen) A 4096 = true) :
    k u = execMmapAt u A 4096 0#64 (u.mem.unmapNonFrozen A 4096) (u.mem.countRw A 4096) := by
  have KR := k_mmap hk u h8
  have r0 : u.readReg64 Reg.x0 = A := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h0
  have r1 : u.readReg64 Reg.x1 = 4096#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h1
  have r2 : u.readReg64 Reg.x2 = 0#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h2
  have r3 : u.readReg64 Reg.x3 = 0x32#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h3
  have r5 : u.readReg64 Reg.x5 = 0#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h5
  have p : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := rfl
  have c1 : ¬ A.toNat < 65536 := by omega
  unfold execMmapRel at KR
  simp only [r0, r1, r2, r3, r5, p] at KR
  simp [MMAP_PROT_RW, MMAP_PROT_NONE, MMAP_FLAGS_PRIVATE_ANON, MMAP_FLAGS_PRIVATE_ANON_STACK,
    MMAP_FLAGS_PRIVATE_ANON_FIXED, PAGE_SIZE, MMAP_MIN_ADDR, hal, c1, hhi, hnf] at KR
  exact KR

theorem fx_parts (u : State) (A : BitVec 64) (M : Memory) (n : Nat) :
    (execMmapAt u A 4096 0#64 M n).mem = mzM M A 4096 ∧
      (execMmapAt u A 4096 0#64 M n).regs.read 0 = A ∧
      (execMmapAt u A 4096 0#64 M n).status = u.status ∧
      (execMmapAt u A 4096 0#64 M n).os = fxOs u.os n := by
  unfold execMmapAt
  rw [if_pos (by decide)]
  cases n with
  | zero => exact ⟨rfl, by simp [CpuState.writeReg64, CpuState.writeReg, CpuState.advancePC,
      CpuState.setMem, rd_wr], rfl, rfl⟩
  | succ n => exact ⟨rfl, by simp [CpuState.writeReg64, CpuState.writeReg, CpuState.advancePC,
      CpuState.setMem, CpuState.setPhysMemAvail, rd_wr], rfl, rfl⟩

theorem unf_cells_frozen {m : Memory} {A a : BitVec 64} {L : Nat} (h : (m.perm a).frozen = true) :
    (m.unmapNonFrozen A L).cells a = m.cells a := by
  unfold Mem.unmapNonFrozen; dsimp only
  rw [if_neg (by simp [h])]

theorem mzM_frozen {m : Memory} {x a : BitVec 64} {n : Nat} (h : (m.perm a).frozen = true) :
    (mzM m x n).cells a = m.cells a := by
  unfold mzM
  have hp : (m.mapZero x n).cells a = m.cells a := mapZero_frozen h
  have hq : (m.mapZero x n).perm a = m.perm a := by unfold Mem.perm; rw [hp]
  rw [spnf_cells_neg (by rw [hq]; simp [h]), hp]

theorem fx_wrap (u : State) (A : BitVec 64) (n : Nat) :
    (wrapSvcState u (execMmapAt u A 4096 0#64 (u.mem.unmapNonFrozen A 4096) n)).mem =
      mzM (u.mem.unmapNonFrozen A 4096) A 4096 := by
  rw [wrap_eq _ _ (fun a ha => by
    rw [(fx_parts _ _ _ _).1]
    have hf : ((u.mem.unmapNonFrozen A 4096).perm a).frozen = true := by
      unfold Mem.perm; rw [unf_cells_frozen ha]; exact ha
    rw [mzM_frozen hf, unf_cells_frozen ha]), (fx_parts _ _ _ _).1]

theorem bv5_small (i : BitVec 5) (h : i.toNat ≤ 5 ∨ i.toNat = 8) :
    i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 ∨ i = 8#5 := by
  have e : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 ∨
      i.toNat = 8 := by omega
  rcases e with e | e | e | e | e | e | e
  · exact Or.inl (BitVec.eq_of_toNat_eq e)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq e))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq e)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq e))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq e))))))

attribute [local irreducible] sxtwV zx

theorem mmapFxRun {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {av : BitVec 5 → BitVec 64} {r : BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} (hk : KernelOk k)
    (hS : ∀ b, SV (E b) (S b) 0x100d114#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x60 ≤ B.toNat)
    (hvm : ∀ i, i < 4 → ¬ Win B 0x60 (vmlockAddr + BitVec.ofNat 64 i))
    (hBh : B.toNat < 2 ^ 48)
    (hW : ∀ b a, Win B 0x60 a → IsRw (m b) a)
    (hlk : ∀ b, (m b).read32 vmlockAddr = 0#32) (hrw : ∀ b, Q772.RwN (m b) vmlockAddr 4)
    (hva : ∀ b (i : BitVec 5), i.toNat ≤ 5 → v b i = av i) (hr : ∀ b, v b 30 = r)
    (ha1 : av 1#5 = 4096#64) (h5 : av 5#5 = 0#64)
    (hp2 : sxtwV (zx (av 2#5)) = 0#64) (hp3 : sxtwV (zx (av 3#5)) = 0x32#64)
    (hfx : (zx (av 3#5)).getLsbD 4 = true)
    (hAal : (av 0#5).toNat % 4096 = 0) (hAlo : 65536 ≤ (av 0#5).toNat)
    (hAhi : (av 0#5).toNat + 4096 ≤ 2 ^ 48)
    (hNF : ∀ b, (m b).allPerm (fun p => !p.frozen) (av 0#5) 4096 = true)
    (hD : ∀ a, Win B 0x60 a → ¬ (a - av 0#5).toNat < 4096)
    (h : ∀ (T U : Bool → State) (M : Bool → Memory),
      (∀ b, Q772.Wrote (Win B 0x60) (m b) (U b).mem) → (∀ b, (U b).os = O b) →
      (∀ b, Q772.Wrote (Win B 0x60) (mzM ((U b).mem.unmapNonFrozen (av 0#5) 4096) (av 0#5) 4096) (M b)) →
      (∀ b, SV (E b) (T b) r B (M b) (mmRegsI (v b) av (av 0#5)) none
        (fxOs (O b) ((U b).mem.countRw (av 0#5) 4096))) → TR k s T Q) :
    TR k s S Q := by
  have hB40 : 0x40 ≤ B.toNat := by omega
  have hAn : (B + 0xffffffffffffffc0#64).toNat = B.toNat - 0x40 :=
    toNat_subc B 0x40 hB40 (by decide) (by decide)
  have hA8 : (B + 0xffffffffffffffc0#64 + 8#64).toNat = B.toNat - 0x40 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hA16 : (B + 0xffffffffffffffc0#64 + 16#64).toNat = B.toNat - 0x40 + 16 := by
    rw [toNat_addc _ 16 (by omega), hAn]
  have hA24 : (B + 0xffffffffffffffc0#64 + 16#64 + 8#64).toNat = B.toNat - 0x40 + 24 := by
    rw [toNat_addc _ 8 (by omega), hA16]
  have hA32 : (B + 0xffffffffffffffc0#64 + 32#64).toNat = B.toNat - 0x40 + 32 := by
    rw [toNat_addc _ 32 (by omega), hAn]
  have hA40 : (B + 0xffffffffffffffc0#64 + 32#64 + 8#64).toNat = B.toNat - 0x40 + 40 := by
    rw [toNat_addc _ 8 (by omega), hA32]
  have hA48 : (B + 0xffffffffffffffc0#64 + 0x30#64).toNat = B.toNat - 0x40 + 48 := by
    rw [toNat_addc _ 48 (by omega), hAn]
  have hA56 : (B + 0xffffffffffffffc0#64 + 0x30#64 + 8#64).toNat = B.toNat - 0x40 + 56 := by
    rw [toNat_addc _ 8 (by omega), hA48]
  have hAl : (B + 0xffffffffffffffc0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (B + 0xffffffffffffffc0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have sBB : ∀ a, Win B 0x40 a → Win B 0x60 a := fun a => win_mono (Nat.le_refl _) (by omega)
  have sB1 : ∀ a, Win B 0x10 a → Win B 0x60 a := fun a => win_mono (Nat.le_refl _) (by omega)
  have sB2 : ∀ a, Win B 0x20 a → Win B 0x60 a := fun a => win_mono (Nat.le_refl _) (by omega)
  have sAB : ∀ a, Win (B + 0xffffffffffffffc0#64) 0x20 a → Win B 0x60 a :=
    fun a => win_mono (by rw [hAn]; omega) (by rw [hAn]; omega)
  have W40 : ∀ b a, Win B 0x40 a → IsRw (m b) a := fun b a ha => hW b a (sBB a ha)
  have w0 := fun b => win_rw (o := 0) (W40 b) (by rw [hAn]; rfl) (by omega) hB40
  have w8 := fun b => win_rw (o := 8) (W40 b) hA8 (by omega) hB40
  have w16 := fun b => win_rw (o := 16) (W40 b) hA16 (by omega) hB40
  have w24 := fun b => win_rw (o := 24) (W40 b) hA24 (by omega) hB40
  have w32 := fun b => win_rw (o := 32) (W40 b) hA32 (by omega) hB40
  have w40 := fun b => win_rw (o := 40) (W40 b) hA40 (by omega) hB40
  have i0 : Q772.InSet (Win B 0x40) (B + 0xffffffffffffffc0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) hB40
  have i8 := win_set (B := B) (n := 0x40) (o := 8) hA8 (by omega) hB40
  have i16 := win_set (B := B) (n := 0x40) (o := 16) hA16 (by omega) hB40
  have i24 := win_set (B := B) (n := 0x40) (o := 24) hA24 (by omega) hB40
  have i32 := win_set (B := B) (n := 0x40) (o := 32) hA32 (by omega) hB40
  have i40 := win_set (B := B) (n := 0x40) (o := 40) hA40 (by omega) hB40
  have i48 := win_set (B := B) (n := 0x10) (o := 0) (by rw [hA48]; omega) (by omega) (by omega)
  have i56 := win_set (B := B) (n := 0x10) (o := 8) (by rw [hA56]; omega) (by omega) (by omega)
  -- stp x29, x30, [sp, #-0x40]!
  refine stStpPre hS hlt hal 0xc114 0xffffffffffffffc0#64 0x100d118#64 rfl (w0 ·) (w8 ·) (fun T1 h1 => ?_)
  -- tst x5, #0xfff
  refine stF h1 hlA 0xc118 (.logicalImm .W64 .ANDS .xzr (.gpr 5#5) 0xfff#64) 0x100d11c#64
    (fun _ => tstP (av 5#5 &&& 0xfff#64)) rfl
    (fun b => by
      rw [x_tst5, show (T1 b).regs.read 5#5 = av 5#5 from ((h1 b).regs 5#5).trans (hva b 5#5 (by decide)), (h1 b).pc]; rfl)
    (fun T2 h2 => ?_) (hi := fun e => by cases e)
  -- mov x29, sp
  refine stR_q837l h2 hlA 0xc11c (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100d120#64 29
    (fun _ => B + 0xffffffffffffffc0#64) rfl
    (fun b => by
      rw [Q812W2.x_movsp, show (T2 b).regs.write 29 (T2 b).sp =
        (T2 b).regs.write 29 (B + 0xffffffffffffffc0#64) by rw [(h2 b).sp], (h2 b).pc]
      rfl) (fun T3 h3 => ?_)
    (hi := fun e => by cases e)
  -- b.ne (not taken)
  refine stJ_q837l h3 hlA 0xc120 (.bCond .NE 0x70#64) 0x100d124#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcN _ _ _ (by rw [(h3 b).fl _ rfl]; exact c_ne_tst _ (by rw [h5]; rfl)), (h3 b).pc]
      rfl) (fun T4 h4 => ?_)
  -- stp x19, x20, [sp, #0x10]
  refine stStp h4 hlA hAl 0xc124 19 20 16#64 0x100d128#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w16 b)))
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (w24 b))) (fun T5 h5' => ?_)
  -- mov x20, x0
  refine stR_q837l h5' hlA 0xc128 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) 0x100d12c#64 20
    (fun _ => av 0#5) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T5 b).regs.read 0#5 = av 0#5 from ((h5' b).regs 0#5).trans (hva b 0#5 (by decide)), (h5' b).pc]
      rfl) (fun T6 h6 => ?_)
  -- mov x0, #0x7ffffffffffffffe
  refine stR_q837l h6 hlA 0xc12c (.logicalImm .W64 .ORR (.gpr 0#5) .xzr 0x7ffffffffffffffe#64) 0x100d130#64 0
    (fun _ => 0x7ffffffffffffffe#64) rfl
    (fun b => by rw [x_movImm, (h6 b).pc]; rfl) (fun T7 h7 => ?_)
  -- cmp x1, x0
  refine stF h7 hlA 0xc130 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 0#5) .LSL 0) 0x100d134#64
    (fun _ => (AddWithCarry64 (av 1#5) (~~~0x7ffffffffffffffe#64) true).2) rfl
    (fun b => by
      rw [Q812Re.x_cmp64 _ _ _ rfl rfl, show (T7 b).regs.read 1#5 = av 1#5 from ((h7 b).regs 1#5).trans (hva b 1#5 (by decide)),
        show (T7 b).regs.read 0#5 = 0x7ffffffffffffffe#64 from (h7 b).regs 0#5, (h7 b).pc]
      rfl) (fun T8 h8 => ?_) (hi := fun e => by cases e)
  -- b.hi (not taken)
  refine stJ_q837l h8 hlA 0xc134 (.bCond .HI 0x74#64) 0x100d138#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcN _ _ _ (by
        rw [(h8 b).fl _ rfl, Q812Re.c_hi64]
        exact decide_eq_false (by rw [ha1]; decide)), (h8 b).pc]
      rfl) (fun T9 h9 => ?_)
  -- stp x21, x22, [sp, #0x20]
  refine stStp h9 hlA hAl 0xc138 21 22 32#64 0x100d13c#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _
      (Q772.rwN_write64_q837l _ _ (w32 b)))))
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _
      (Q772.rwN_write64_q837l _ _ (w40 b))))) (fun T10 h10 => ?_)
  have W3 : ∀ b, Q772.Wrote (Win B 0x40) (m b) (((((((m b).write64 (B + 0xffffffffffffffc0#64) (v b 29)).write64
      (B + 0xffffffffffffffc0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffc0#64 + 16#64)
      (v b 19)).write64 (B + 0xffffffffffffffc0#64 + 16#64 + 8#64) (v b 20)).write64
      (B + 0xffffffffffffffc0#64 + 32#64) (v b 21)).write64 (B + 0xffffffffffffffc0#64 + 32#64 + 8#64) (v b 22)) :=
    fun b => Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64'
      (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (w0 b)) _ _ i8 (w8 b))
      _ _ i16 (w16 b)) _ _ i24 (w24 b)) _ _ i32 (w32 b)) _ _ i40 (w40 b)
  -- mov w19, w3
  refine stR_q837l h10 hlA 0xc13c (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 3#5) .LSL 0) 0x100d140#64 19
    (fun _ => zx (av 3#5)) rfl
    (fun b => by
      rw [x_movw _ _ _ rfl rfl, ← zx_def, show (T10 b).regs.read 3#5 = av 3#5 from ((h10 b).regs 3#5).trans (hva b 3#5 (by decide)), (h10 b).pc]
      rfl) (fun T11 h11 => ?_)
  -- mov w22, w2
  refine stR_q837l h11 hlA 0xc140 (.logicalShift .W32 .ORR (.gpr 22#5) .xzr (.gpr 2#5) .LSL 0) 0x100d144#64 22
    (fun _ => zx (av 2#5)) rfl
    (fun b => by
      rw [x_movw _ _ _ rfl rfl, ← zx_def, show (T11 b).regs.read 2#5 = av 2#5 from ((h11 b).regs 2#5).trans (hva b 2#5 (by decide)), (h11 b).pc]
      rfl) (fun T12 h12 => ?_)
  -- mov w21, w4
  refine stR_q837l h12 hlA 0xc144 (.logicalShift .W32 .ORR (.gpr 21#5) .xzr (.gpr 4#5) .LSL 0) 0x100d148#64 21
    (fun _ => zx (av 4#5)) rfl
    (fun b => by
      rw [x_movw _ _ _ rfl rfl, ← zx_def, show (T12 b).regs.read 4#5 = av 4#5 from ((h12 b).regs 4#5).trans (hva b 4#5 (by decide)), (h12 b).pc]
      rfl) (fun T13 h13 => ?_)
  -- tbnz w19, #4 (taken)
  refine stJ_q837l h13 hlA 0xc148 (.tbz .W32 true (.gpr 19#5) 4 0x74#64) 0x100d1bc#64 rfl
    (fun b => by
      rw [x_tbnz4T _ 19#5 rfl (by rw [show (T13 b).regs.read 19#5 = zx (av 3#5) from (h13 b).regs 19#5]; exact hfx),
        (h13 b).pc]
      rfl) (fun T14 h14 => ?_)
  have W14 : ∀ b, Q772.Wrote (Win B 0x40) (m b) (T14 b).mem := fun b => by rw [(h14 b).mem]; exact W3 b
  -- stp x1, x5, [sp, #0x30]
  have w48 : ∀ b, Q772.RwN (T14 b).mem (B + 0xffffffffffffffc0#64 + 0x30#64) 8 := fun b i hi => by
    exact (W14 b).isRw_q837l (hW b _ (sB1 _ (i48 i hi)))
  have w56 : ∀ b, Q772.RwN (T14 b).mem (B + 0xffffffffffffffc0#64 + 0x30#64 + 8#64) 8 := fun b i hi => by
    exact (W14 b).isRw_q837l (hW b _ (sB1 _ (i56 i hi)))
  have h14' := fun b => (h14 b).cast_q837l rfl rfl (h14 b).mem.symm (fun _ => rfl)
  refine stStp h14' hlA hAl 0xc1bc 1 5 0x30#64 0x100d1c0#64 rfl w48 w56 (fun T15 h15 => ?_)
  have W6 : ∀ b, Q772.Wrote (Win B 0x10) (T14 b).mem
      (((T14 b).mem.write64 (B + 0xffffffffffffffc0#64 + 0x30#64) (v b 1#5)).write64
        (B + 0xffffffffffffffc0#64 + 0x30#64 + 8#64) (v b 5#5)) := fun b =>
    Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i48 (w48 b)) _ _ i56 (w56 b)
  -- bl __vm_wait
  refine stR_q837l h15 hlA 0xc1c0 (.bl 0x1788#64) 0x100e948#64 30 (fun _ => 0x100d1c4#64) rfl
    (fun b => by rw [x_bl, (h15 b).pc]; rfl) (fun T16 h16 => ?_)
  have M15 : ∀ b, Q772.Wrote (Win B 0x60) (m b)
      (((T14 b).mem.write64 (B + 0xffffffffffffffc0#64 + 0x30#64) (v b 1#5)).write64
        (B + 0xffffffffffffffc0#64 + 0x30#64 + 8#64) (v b 5#5)) := fun b =>
    ((W14 b).mono_q837l sBB).trans_q837l ((W6 b).mono_q837l sB1)
  have hsA : 0x20 ≤ (B + 0xffffffffffffffc0#64).toNat := by rw [hAn]; omega
  refine Q812CF4.vmwaitRun2 (r := 0x100d1c4#64) h16 hlA hAl hsA (fun i hi hw => hvm i hi (sAB _ hw))
    (fun b a ha => (M15 b).isRw_q837l (hW b a (sAB a ha)))
    (fun b => (Q772.read32_congr (P := fun x => ¬ Win B 0x60 x) (fun x hx => (M15 b).rd x hx) _
      (fun i hi => hvm i hi)).trans (hlk b))
    (fun b => (M15 b).rwN (hrw b)) (fun b => rfl) (fun T17 M17 W17 h17 => ?_)
  -- the saved x1, x5
  have nA : ∀ x, Q772.InSet (Win B 0x10) x 8 → ∀ i, i < 8 →
      ¬ Win (B + 0xffffffffffffffc0#64) 0x20 (x + BitVec.ofNat 64 i) := fun x hx i hi hw => by
    have := hx i hi; unfold Win at this hw; rw [hAn] at hw; omega
  have hr1 : ∀ b, (M17 b).read64 (B + 0xffffffffffffffc0#64 + 0x30#64) = v b 1#5 := fun b => by
    rw [Q772.read64_congr_q837l (P := fun y => ¬ Win (B + 0xffffffffffffffc0#64) 0x20 y)
      (fun y hy => (W17 b).rd y hy) _ (nA _ i48),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
        (by decide) (by decide)), Q772.read64_write64_same]
    rfl
  have hr5 : ∀ b, (M17 b).read64 (B + 0xffffffffffffffc0#64 + 0x30#64 + 8#64) = v b 5#5 := fun b => by
    rw [Q772.read64_congr_q837l (P := fun y => ¬ Win (B + 0xffffffffffffffc0#64) 0x20 y)
      (fun y hy => (W17 b).rd y hy) _ (nA _ i56), Q772.read64_write64_same]
    rfl
  have M17w : ∀ b, Q772.Wrote (Win B 0x60) (m b) (M17 b) := fun b =>
    (M15 b).trans_q837l ((W17 b).mono_q837l sAB)
  -- ldp x1, x5, [sp, #0x30]
  refine stLdp h17 hlA hAl 0xc1c4 1 5 0x30#64 0x100d1c8#64 rfl
    (fun b i hi => (M17w b).isRw_q837l (hW b _ (sB1 _ (i48 i hi))))
    (fun b i hi => (M17w b).isRw_q837l (hW b _ (sB1 _ (i56 i hi)))) (fun T18 h18 => ?_)
  have H18 := fun b => (h18 b).cast_q837l rfl rfl rfl (v' := upd (upd (vwRegs (upd (upd (upd (upd
      (upd (upd (upd (v b) 29#5 (B + 0xffffffffffffffc0#64)) 20#5 (av 0#5)) 0#5 0x7ffffffffffffffe#64)
      19#5 (zx (av 3#5))) 22#5 (zx (av 2#5))) 21#5 (zx (av 4#5))) 30#5 0x100d1c4#64)) 1#5 (av 1#5))
      5#5 (av 5#5)) (fun j => by
        rw [hr1 b, hr5 b, hva b 1#5 (by decide), hva b 5#5 (by decide)]; rfl)
  clear h18
  -- b 0x100d14c
  refine stJ_q837l H18 hlA 0xc1c8 (.b 0xffffffffffffff84#64) 0x100d14c#64 rfl
    (fun b => by rw [x_b_q837l, (H18 b).pc]; rfl) (fun T19 h19 => ?_)
  -- sxtw x2, w22
  refine stR_q837l h19 hlA 0xc14c (.bitfield .W64 .SBFM (.gpr 2#5) (.gpr 22#5) 0 31) 0x100d150#64 2
    (fun _ => sxtwV (zx (av 2#5))) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T19 b).regs.read 22#5 = zx (av 2#5) from (h19 b).regs 22#5, (h19 b).pc]
      rfl) (fun T20 h20 => ?_)
  -- sxtw x4, w21
  refine stR_q837l h20 hlA 0xc150 (.bitfield .W64 .SBFM (.gpr 4#5) (.gpr 21#5) 0 31) 0x100d154#64 4
    (fun _ => sxtwV (zx (av 4#5))) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T20 b).regs.read 21#5 = zx (av 4#5) from (h20 b).regs 21#5, (h20 b).pc]
      rfl) (fun T21 h21 => ?_)
  -- mov x0, x20
  refine stR_q837l h21 hlA 0xc154 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) 0x100d158#64 0
    (fun _ => av 0#5) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T21 b).regs.read 20#5 = av 0#5 from (h21 b).regs 20#5, (h21 b).pc]
      rfl) (fun T22 h22 => ?_)
  -- sxtw x3, w19
  refine stR_q837l h22 hlA 0xc158 (.bitfield .W64 .SBFM (.gpr 3#5) (.gpr 19#5) 0 31) 0x100d15c#64 3
    (fun _ => sxtwV (zx (av 3#5))) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T22 b).regs.read 19#5 = zx (av 3#5) from (h22 b).regs 19#5, (h22 b).pc]
      rfl) (fun T23 h23 => ?_)
  -- movz x8, #222
  refine stR_q837l h23 hlA 0xc15c (.moveWide .W64 .MOVZ (.gpr 8#5) 0xde#16 0) 0x100d160#64 8
    (fun _ => 222#64) rfl
    (fun b => by rw [x_movz _ _ _ rfl, (h23 b).pc]; rfl) (fun U hU => ?_)
  -- the kernel's fixed mmap at the svc
  have e0 : ∀ b, (U b).regs.read 0#5 = av 0#5 := fun b => (hU b).regs 0#5
  have e1 : ∀ b, (U b).regs.read 1#5 = av 1#5 := fun b => (hU b).regs 1#5
  have e2 : ∀ b, (U b).regs.read 2#5 = sxtwV (zx (av 2#5)) := fun b => (hU b).regs 2#5
  have e3 : ∀ b, (U b).regs.read 3#5 = sxtwV (zx (av 3#5)) := fun b => (hU b).regs 3#5
  have e5 : ∀ b, (U b).regs.read 5#5 = av 5#5 := fun b => (hU b).regs 5#5
  have e8 : ∀ b, (U b).regs.read 8#5 = 222#64 := fun b => (hU b).regs 8#5
  have UW : ∀ b, Q772.Wrote (Win B 0x60) (m b) (U b).mem := fun b => by rw [(hU b).mem]; exact M17w b
  have KF : ∀ b, k (U b) = execMmapAt (U b) (av 0#5) 4096 0#64 ((U b).mem.unmapNonFrozen (av 0#5) 4096)
      ((U b).mem.countRw (av 0#5) 4096) := fun b =>
    fx_k hk _ (e0 b) ((e1 b).trans ha1) ((e2 b).trans hp2) ((e3 b).trans hp3) ((e5 b).trans h5) (e8 b)
      hAal hAlo hAhi (by rw [allPerm_congr_q837l (fun a => (UW b).perm a)]; exact hNF b)
  have RUN : ∀ b, (k (U b)).status = .Running := fun b => by
    rw [KF b, (fx_parts _ _ _ _).2.2.1]; exact (hU b).status
  have KR : ∀ b, execMmapRel (U b) (k (U b)) := fun b => k_mmap hk _ (e8 b)
  -- svc #0
  refine svKI hU hlA 0xc160 222#64 (av 0#5)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl (fun b => rfl)
    (fun i hi => by
      rcases bv5_small i hi with e | e | e | e | e | e | e <;> subst e <;> rfl)
    (fun b => mmap_ret (KR b) (RUN b)) (fun b => by rw [KF b]; exact (fx_parts _ _ _ _).2.1) RUN
    (fun T24 hT24 h24 => ?_)
  have MK : ∀ b, (wrapSvcState (U b) (k (U b))).mem = mzM ((U b).mem.unmapNonFrozen (av 0#5) 4096) (av 0#5) 4096 :=
    fun b => by rw [KF b]; exact fx_wrap _ _ _
  have OK : ∀ b, (k (U b)).os = fxOs (O b) ((U b).mem.countRw (av 0#5) 4096) := fun b => by
    rw [KF b, (fx_parts _ _ _ _).2.2.2, (hU b).os]
  -- the kernel's memory on the stack
  have CK : ∀ b a, Win B 0x60 a → (wrapSvcState (U b) (k (U b))).mem.cells a = (U b).mem.cells a :=
    fun b a ha => by rw [MK b, mzM_out_q837l (hD a ha), unf_cells_out_q837l (hD a ha)]
  have WK : ∀ b a, Win B 0x60 a → IsRw (wrapSvcState (U b) (k (U b))).mem a := fun b a ha =>
    cells_isRw (CK b a ha) ((UW b).isRw_q837l (hW b a ha))
  -- cmp x20, #0
  refine stF h24 hlA 0xc164 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0#12 false) 0x100d168#64
    (fun _ => (AddWithCarry64 (av 0#5) (~~~0#64) true).2) rfl
    (fun b => by
      rw [x_cmp0, show (T24 b).regs.read 20#5 = av 0#5 from (h24 b).regs 20#5, (h24 b).pc]; rfl)
    (fun T25 h25 => ?_) (hi := fun e => by cases e)
  -- ccmn x0, #1, #0, eq
  refine stF h25 hlA 0xc168 (.condCompareImm .W64 false (.gpr 0#5) 1#5 0#4 .EQ) 0x100d16c#64
    (fun _ => if ConditionHolds .EQ (AddWithCarry64 (av 0#5) (~~~0#64) true).2 = true then
      (AddWithCarry64 (av 0#5) 1#64 false).2 else PState.ofBits4 0#4) rfl
    (fun b => by
      rw [x_ccmn, (h25 b).fl _ rfl, show (T25 b).regs.read 0#5 = av 0#5 from
        (h25 b).regs 0#5, (h25 b).pc]; rfl)
    (fun T26 h26 => ?_) (hi := fun e => by cases e)
  -- b.ne 0x100d180 (taken)
  refine stJ_q837l h26 hlA 0xc16c (.bCond .NE 0x14#64) 0x100d180#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcT _ _ _ (by rw [(h26 b).fl _ rfl]; exact c_ne_ccmn _ _ (by omega)), (h26 b).pc]
      rfl) (fun T27 h27 => ?_)
  -- the frame's bytes
  have R : ∀ b a, Win B 0x40 a → ¬ Win B 0x10 a → (wrapSvcState (U b) (k (U b))).mem.read8 a =
      (((((((m b).write64 (B + 0xffffffffffffffc0#64) (v b 29)).write64
      (B + 0xffffffffffffffc0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffc0#64 + 16#64)
      (v b 19)).write64 (B + 0xffffffffffffffc0#64 + 16#64 + 8#64) (v b 20)).write64
      (B + 0xffffffffffffffc0#64 + 32#64) (v b 21)).write64 (B + 0xffffffffffffffc0#64 + 32#64 + 8#64)
      (v b 22)).read8 a := fun b a ha hb => by
    have nA' : ¬ Win (B + 0xffffffffffffffc0#64) 0x20 a := by
      intro hw; unfold Win at ha hw; rw [hAn] at hw; omega
    exact (cells_read8 (CK b a (sBB a ha))).trans ((congrArg (fun M : Memory => M.read8 a) (hU b).mem).trans
      (((W17 b).rd a nA').trans (((W6 b).rd a hb).trans (congrArg (fun M : Memory => M.read8 a) (h14 b).mem))))
  have rd : ∀ b (x : BitVec 64), Q772.InSet (Win B 0x40) x 8 → (∀ i, i < 8 → ¬ Win B 0x10 (x + BitVec.ofNat 64 i)) →
      (wrapSvcState (U b) (k (U b))).mem.read64 x =
      (((((((m b).write64 (B + 0xffffffffffffffc0#64) (v b 29)).write64
      (B + 0xffffffffffffffc0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffc0#64 + 16#64)
      (v b 19)).write64 (B + 0xffffffffffffffc0#64 + 16#64 + 8#64) (v b 20)).write64
      (B + 0xffffffffffffffc0#64 + 32#64) (v b 21)).write64 (B + 0xffffffffffffffc0#64 + 32#64 + 8#64)
      (v b 22)).read64 x := fun b x hx hx' =>
    Q772.read64_congr_q837l (P := fun a => Win B 0x40 a ∧ ¬ Win B 0x10 a) (fun a ha => R b a ha.1 ha.2) x
      (fun i hi => ⟨hx i hi, hx' i hi⟩)
  have nW : ∀ (x : BitVec 64) (o : Nat), x.toNat = B.toNat - 0x40 + o → o + 8 ≤ 0x30 →
      ∀ i, i < 8 → ¬ Win B 0x10 (x + BitVec.ofNat 64 i) := fun x o hx ho i hi hw => by
    unfold Win at hw
    rw [toNat_addc _ i (by omega), hx] at hw; omega
  have n0 := nW _ 0 (by rw [hAn]; omega) (by omega)
  have n8 := nW _ 8 hA8 (by omega)
  have n16 := nW _ 16 hA16 (by omega)
  have n24 := nW _ 24 hA24 (by omega)
  have n32 := nW _ 32 hA32 (by omega)
  have n40 := nW _ 40 hA40 (by omega)
  have F := fun b => rd_frame6 (m b) (B + 0xffffffffffffffc0#64) (v b 29) (v b 30) (v b 19) (v b 20) (v b 21) (v b 22)
  have rw8 : ∀ b x, Q772.InSet (Win B 0x40) x 8 → Q772.RwN (wrapSvcState (U b) (k (U b))).mem x 8 :=
    fun b x hx i hi => WK b _ (sBB _ (hx i hi))
  -- ldp x19, x20, [sp, #0x10]
  refine stLdp h27 hlA hAl 0xc180 19 20 16#64 0x100d184#64 rfl
    (fun b => rw8 b _ i16) (fun b => rw8 b _ i24) (fun T28 h28 => ?_)
  -- ldp x21, x22, [sp, #0x20]
  refine stLdp h28 hlA hAl 0xc184 21 22 32#64 0x100d188#64 rfl
    (fun b => rw8 b _ i32) (fun b => rw8 b _ i40) (fun T29 h29 => ?_)
  -- ldp x29, x30, [sp], #0x40
  refine stLdpPost h29 hlA hAl 0xc188 0x40#64 0x100d18c#64 rfl
    (fun b => rw8 b _ i0) (fun b => rw8 b _ i8) (fun T30 h30 => ?_)
  have hSP : B + 0xffffffffffffffc0#64 + 0x40#64 = B := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero B
  have H30 := fun b => (h30 b).cast_q837l rfl hSP rfl
    (fun j => by
      refine restore6 _ (mmRegsI (v b) av (av 0#5)) _ _ _ _ _ _ ?_
        ((rd b _ i16 n16).trans (F b).2.2.1) ((rd b _ i24 n24).trans (F b).2.2.2.1)
        ((rd b _ i32 n32).trans (F b).2.2.2.2.1) ((rd b _ i40 n40).trans (F b).2.2.2.2.2)
        ((rd b _ i0 n0).trans (F b).1) ((rd b _ i8 n8).trans (F b).2.1) j
      intro j n19 n20 n21 n22 n29 n30
      simp only [upd_apply, mmRegsI, vwRegs]
      by_cases a0 : j = 0#5
      · subst a0; simp
      by_cases a1 : j = 1#5
      · subst a1; simp [hva b 1#5 (by decide)]
      by_cases a2 : j = 2#5
      · subst a2; simp
      by_cases a3 : j = 3#5
      · subst a3; simp
      by_cases a4 : j = 4#5
      · subst a4; simp
      by_cases a5 : j = 5#5
      · subst a5; simp [hva b 5#5 (by decide)]
      by_cases a8 : j = 8#5
      · subst a8; simp
      simp [a0, a1, a2, a3, a4, a5, a8, n19, n20, n21, n22, n29, n30])
  -- b __syscall_ret
  refine stJ_q837l H30 hlt 0xc18c (.b 0xffffffffffffe070#64) 0x100b1fc#64 rfl
    (fun b => by rw [x_b_q837l, (H30 b).pc]; rfl) (fun T31 h31 => ?_)
  refine sysretRun (r := r) (x := av 0#5) h31 hlt hal (by omega)
    (fun b a ha => WK b a (sB2 a ha)) (fun b => by simp only [mmRegsI, upd]; exact hr b) (fun b => rfl)
    (by omega) (fun T32 M32 W32 h32 => ?_)
  refine h T32 U M32 UW (fun b => (hU b).os) (fun b => ?_) (fun b => ?_)
  · rw [← MK b]; exact (W32 b).mono_q837l sB2
  · have := h32 b; rw [OK b] at this; exact this

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZO
/-!
# q812 `__malloc_alloc_meta` (Brief R): the first `brk` area (`ctx.brk = 0`)

`b1Run`: from `0x100bc34` with `ctx.brk = 0` (`ldr`, `cmn`/`b.eq` not taken, `cbz` taken): `brk(0)`
returns the break `S` (= its start), `B0 = alB S` rounds it up to a page, `ctx.brk := B0`,
`brk(B0 + 8192)`, `cmp`/`b.ne`:
* failure (`HF`): the tail at `0x100bc5c` as in `b2Run` (`ctx.brk := -1`), at `0x100bc70`;
* success (`HS`): `ldr x0, [x1, #0x398]` (= `B0`), `x21 = B0 + 4096`, the `mmap` arguments
  `(B0, 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0)` and `bl mmap`, at
  `0x100d114` with `[B0, B0 + 8192)` mapped zero-filled read-write.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sBc sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem b1o_parts (u : State) (B0 : BitVec 64) :
    let r := ((((u.setBrk (B0 + 8192#64)).setMem (u.mem.mapZero B0 8192)).setPhysMemAvail
      (u.physMemAvail - 8192)).writeReg64 Reg.x0 (B0 + 8192#64)).advancePC
    r.os = b1Os u.os B0 ∧ r.mem = u.mem.mapZero B0 8192 ∧ r.regs.read 0 = B0 + 8192#64 ∧
      r.status = u.status := by
  simp [CpuState.setMem, CpuState.setPhysMemAvail, CpuState.setBrk, b1Os, CpuState.physMemAvail, rd_wr]

theorem brk1_ok (u : State) {S : BitVec 64} (h0 : u.regs.read 0#5 = alB S + 8192#64)
    (hb : u.brk = S) (hbs : u.brkStart = S) (hS : 65536 ≤ S.toNat)
    (hG : B1G u.mem S) (hph : 8192 ≤ u.physMemAvail) :
    execBrk u = ((((u.setBrk (alB S + 8192#64)).setMem (u.mem.mapZero (alB S) 8192)).setPhysMemAvail
      (u.physMemAvail - 8192)).writeReg64 Reg.x0 (alB S + 8192#64)).advancePC := by
  obtain ⟨g1, g2, g3⟩ := hG
  have e1 : BRK_GUARD_GAP = 1048576 := rfl
  have e2 : USER_VA_LIMIT = 2 ^ 48 := rfl
  rw [e1, e2] at g2
  have hn := alB_nat_q837l S
  have hP : pageAlignUp S.toNat = (alB S).toNat := by
    unfold pageAlignUp PAGE_SIZE; omega
  have eA : (alB S + 8192#64).toNat = (alB S).toNat + 8192 := toNat_add_ofNat_q837l _ _ (by omega)
  have r0 : u.readReg64 Reg.x0 = alB S + 8192#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h0
  have hz : ((alB S + 8192#64 == 0#64) || (alB S + 8192#64).ult u.brkStart) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, BitVec.ult, decide_eq_false_iff_not]
    refine ⟨fun h => ?_, ?_⟩
    · have := congrArg BitVec.toNat h; rw [eA] at this; simp at this
    · rw [eA, hbs]; omega
  have p1 : pageAlignUp (alB S + 8192#64).toNat = (alB S).toNat + 8192 := by
    rw [eA]; unfold pageAlignUp PAGE_SIZE; omega
  have eC : BitVec.ofNat 64 (alB S).toNat = alB S := by simp
  have n1 : ((alB S).toNat + 8192 == (alB S).toNat) = false := by simp
  have n2 : ¬ (alB S).toNat + 8192 < (alB S).toNat := by omega
  have n3 : (alB S).toNat + 8192 - (alB S).toNat = 8192 := by omega
  have g2' : (alB S).toNat + 8192 + BRK_GUARD_GAP ≤ USER_VA_LIMIT := by rw [e1, e2]; exact g2
  unfold execBrk
  simp only [r0, hz, hb, hP, p1, eC, n1, n2, n3, if_false, Bool.false_eq_true]
  simp [g2', g3, hph]

theorem brk1_fail (u : State) {S : BitVec 64} (h0 : u.regs.read 0#5 = alB S + 8192#64)
    (hb : u.brk = S) (hbs : u.brkStart = S) (hS : 65536 ≤ S.toNat)
    (hG : ¬ B1G u.mem S) :
    execBrk u = (u.writeReg64 Reg.x0 S).advancePC := by
  have e1 : BRK_GUARD_GAP = 1048576 := rfl
  have e2 : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hn := alB_nat_q837l S
  have r0 : u.readReg64 Reg.x0 = alB S + 8192#64 := (Q812Sv.readReg64_gpr _ _ (by decide)).trans h0
  unfold execBrk
  simp only [r0, hb]
  by_cases hq : ((alB S + 8192#64 == 0#64) || (alB S + 8192#64).ult u.brkStart) = true
  · rw [if_pos hq]
  rw [if_neg hq]
  simp only [Bool.or_eq_true, beq_iff_eq, BitVec.ult, decide_eq_true_eq, not_or] at hq
  rw [hbs] at hq
  have hA : (alB S + 8192#64).toNat = (alB S + 8192#64).toNat := rfl
  have hle : S.toNat ≤ (alB S + 8192#64).toNat := by omega
  -- no wrap: `alB S + 8192` is above `S`
  have hw : S.toNat ≤ (alB S).toNat ∧ (alB S + 8192#64).toNat = (alB S).toNat + 8192 := by
    rw [BitVec.toNat_add] at hle ⊢
    have : (8192#64 : BitVec 64).toNat = 8192 := rfl
    rw [this] at hle ⊢
    have hS' := S.isLt
    omega
  have hP : pageAlignUp S.toNat = (alB S).toNat := by
    unfold pageAlignUp PAGE_SIZE; omega
  have p1 : pageAlignUp (alB S + 8192#64).toNat = (alB S).toNat + 8192 := by
    rw [hw.2]; unfold pageAlignUp PAGE_SIZE; omega
  have eC : BitVec.ofNat 64 (alB S).toNat = alB S := by simp
  have n1 : ((alB S).toNat + 8192 == (alB S).toNat) = false := by simp
  have n2 : ¬ (alB S).toNat + 8192 < (alB S).toNat := by omega
  have n3 : (alB S).toNat + 8192 - (alB S).toNat = 8192 := by omega
  simp only [hP, p1, eC, n1, n2, n3, if_false, Bool.false_eq_true]
  have hF : (!decide ((alB S).toNat + 8192 + BRK_GUARD_GAP ≤ USER_VA_LIMIT) ||
      !u.mem.canMap (alB S) (8192 + BRK_GUARD_GAP)) = true := by
    by_cases h1 : (alB S).toNat + 8192 + BRK_GUARD_GAP ≤ USER_VA_LIMIT
    · cases h2 : u.mem.canMap (alB S) (8192 + BRK_GUARD_GAP)
      · simp
      · exact absurd ⟨hw.1, h1, h2⟩ hG
    · simp [h1]
  rw [if_pos hF]

theorem mz_mapped {m : Memory} {x a : BitVec 64} {n : Nat} (h : (m.perm a).mapped = true) :
    (m.mapZero x n).cells a = m.cells a := by
  unfold Mem.mapZero; dsimp only
  rw [if_neg (by simp [h])]

theorem u64_mz {m : Memory} {x y v : BitVec 64} {n : Nat} (h : U64At m x v) :
    U64At (m.mapZero y n) x v := by
  have key : ∀ z, IsRw m z → (m.mapZero y n).cells z = m.cells z := fun z hz =>
    mz_mapped (by rw [hz.1]; rfl)
  exact bytes_tr' (fun z hz => by unfold Mem.perm; rw [key z hz])
    (fun z hz => by unfold Mem.vmMeta; rw [key z hz])
    (fun i hi => by unfold Mem.read8; rw [key _ (h i hi).1]) h

theorem y_subr (u : State) :
    execInstPure (.addSubShift .W64 .SUB (.gpr 21#5) (.gpr 22#5) (.gpr 24#5) .LSL 0) u
      = { u with regs := u.regs.write 21#5 (u.regs.read 22#5 - u.regs.read 24#5), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, Q812C.awc_sub]

theorem sub8k (x : BitVec 64) : x + 8192#64 - 4096#64 = x + 4096#64 := by bv_omega

theorem alB_ne (S : BitVec 64) : alB S + 8192#64 ≠ S := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, alB_nat_q837l] at h1
  have : (8192#64 : BitVec 64).toNat = 8192 := rfl
  rw [this] at h1
  have := S.isLt
  omega

section
variable {s : Bool → State}

theorem b1Run {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    {O : Bool → LinuxOsState} {S0 : BitVec 64} (hk : KernelOk k)
    (hS : ∀ b, SV (s b) (S b) 0x100bc34#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (h1 : ∀ b, v b 1#5 = 0x1011218#64)
    (h20 : ∀ b, v b 20#5 = 0x1011000#64) (h24 : ∀ b, v b 24#5 = 4096#64)
    (u398 : ∀ b, U64At (m b) (mallocCtxAddr + 0x398#64) 0#64)
    (u28 : ∀ b, U64At (m b) (mallocCtxAddr + 0x28#64) 0#64)
    (hb : ∀ b, (O b).brk = S0) (hbs : ∀ b, (O b).brkStart = S0) (hS0 : 65536 ≤ S0.toNat)
    (hph : ∀ b, 8192 ≤ (O b).physMemAvail)
    (hpe : ∀ a, (m false).perm a = (m true).perm a)
    (HF : ∀ (v0 : Bool → BitVec 5 → BitVec 64) (T : Bool → State),
      (∀ b, v0 b 20#5 = 0x1011000#64) → (∀ b, v0 b 24#5 = 4096#64) →
      (∀ b (j : BitVec 5), 25 ≤ j.toNat → v0 b j = v b j) →
      (∀ b, SV (s b) (T b) 0x100bc70#64 B
        (((m b).write64 (mallocCtxAddr + 0x398#64) (alB S0)).write64 (mallocCtxAddr + 0x398#64)
          0xffffffffffffffff#64)
        (v0 b) (some (fsub64 (alB S0 + 8192#64) S0)) (O b)) → TR k s T Q)
    (HS : B1G (m false) S0 → ∀ (v0 : Bool → BitVec 5 → BitVec 64) (T : Bool → State),
      (∀ b (i : BitVec 5), i.toNat ≤ 5 → v0 b i = b1A S0 i) → (∀ b, v0 b 30#5 = 0x100bd28#64) →
      (∀ b, v0 b 20#5 = 0x1011000#64) → (∀ b, v0 b 21#5 = alB S0 + 4096#64) →
      (∀ b, v0 b 22#5 = alB S0 + 8192#64) → (∀ b, v0 b 24#5 = 4096#64) →
      (∀ b (j : BitVec 5), 25 ≤ j.toNat → j ≠ 30#5 → v0 b j = v b j) →
      (∀ b, SV (s b) (T b) 0x100d114#64 B
        (((m b).write64 (mallocCtxAddr + 0x398#64) (alB S0)).mapZero (alB S0) 8192)
        (v0 b) (some (fsub64 (alB S0 + 8192#64) (alB S0 + 8192#64))) (b1Os (O b) (alB S0))) →
      TR k s T Q) :
    TR k s S Q := by
  have hne : ∀ (j : BitVec 5), 25 ≤ j.toNat → ∀ d : BitVec 5, d.toNat < 25 → j ≠ d :=
    fun j hj d hd e => by subst e; omega
  -- ldr x21, [x1, #0x398]
  refine sLd hS hlt 0xac34 .W64 .X64 21 (.Offset (.gpr 1#5) 0x398#64) (mallocCtxAddr + 0x398#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hS b).regs, h1 b, mallocCtxAddr])
    (fun b => (Q812C.u64_read (u398 b)).2) (fun b => by simp [(Q812C.u64_read (u398 b)).1])
    (fun T hT => ?_)
  -- cmn x21, #1
  refine stF hT hlt 0xac38 (.addSubImm .W64 .ADDS .xzr (.gpr 21#5) 0x001#12 false) 0x100bc3c#64
    (fun _ => (AddWithCarry64 0#64 1#64 false).2) rfl
    (fun b => by rw [x_cmn21, (hT b).regs, (hT b).pc]; simp)
    (fun T hT' => ?_) (hi := fun e => by cases e)
  clear hT
  -- b.eq (not taken)
  refine stJ_q837l hT' hlt 0xac3c (.bCond .EQ 0x34#64) 0x100bc40#64 rfl
    (fun b => by
      rw [x_bcEqN _ _ (by
        rw [(hT' b).fl _ rfl]; have := c_eq_cmn1' 0#64 (by decide); simpa [ConditionHolds] using this),
        (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  -- cbz x21 (taken)
  refine stJ_q837l hT hlt 0xac40 (.cbz .W64 false (.gpr 21#5) 0x94#64) 0x100bcd4#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT' => ?_)
  clear hT
  -- mov x8, #0xd6
  refine stR_q837l hT' hlt 0xacd4 (.moveWide .W64 .MOVZ (.gpr 8#5) 0xd6#16 0) 0x100bcd8#64 8
    (fun _ => 214#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  -- mov x0, #0
  refine stR_q837l hT hlt 0xacd8 (.moveWide .W64 .MOVZ (.gpr 0#5) 0x0000#16 0) 0x100bcdc#64 0
    (fun _ => 0#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- svc: brk(0)
  have r0 : ∀ b, (T b).regs.read 0#5 = 0#64 := fun b => by rw [(hT' b).regs]; simp
  have r8 : ∀ b, (T b).regs.read 8#5 = 214#64 := fun b => by rw [(hT' b).regs]; simp
  have hkb : ∀ b, k (T b) = execBrk (T b) := fun b => k_brk hk _ (r8 b)
  have hbT : ∀ b, (T b).brk = S0 := fun b => by
    show (T b).os.brk = S0; rw [(hT' b).os]; exact hb b
  have hk0 : ∀ b, k (T b) = ((T b).writeReg64 Reg.x0 S0).advancePC := fun b => by
    rw [hkb b, brk_zero _ (r0 b), hbT b]
  refine svKB hT' hlt 0xacdc S0 rfl (fun b => by simp) (by simp)
    (fun b => by
      rw [hkb b]; exact brk_ret _ (by rw [← hkb b, hk0 b, (bf_parts _ _).2.2.2]; exact (hT' b).status))
    (fun b => by rw [hk0 b]; exact (bf_parts _ _).2.2.1)
    (fun b => by rw [hk0 b, (bf_parts _ _).2.2.2]; exact (hT' b).status) (fun T2 _ hT2 => ?_)
  have Mm0 : ∀ b, (wrapSvcState (T b) (k (T b))).mem = m b := fun b => by
    rw [wrap_eq _ _ (fun a ha => by rw [hk0 b, (bf_parts _ _).2.1]), hk0 b, (bf_parts _ _).2.1,
      (hT' b).mem]
  have Os0 : ∀ b, (k (T b)).os = O b := fun b => by
    rw [hk0 b, (bf_parts _ _).1, (hT' b).os]
  have hT3 : ∀ b, SV (s b) (T2 b) 0x100bce0#64 B (m b)
      (upd (upd (upd (upd (v b) 21#5 0#64) 8#5 214#64) 0#5 0#64) 0 S0)
      (some (AddWithCarry64 0#64 1#64 false).2) (O b) := fun b => by
    have := hT2 b; rw [Mm0 b, Os0 b] at this; exact this
  clear hT2 hT'
  -- neg x2, x0
  refine stR_q837l hT3 hlt 0xace0 (.addSubShift .W64 .SUB (.gpr 2#5) .xzr (.gpr 0#5) .LSL 0) 0x100bce4#64 2
    (fun _ => -S0) rfl (fun b => by rw [x_neg _ _ _ rfl rfl, (hT3 b).pc]; simp [(hT3 b).regs])
    (fun T hT => ?_)
  clear hT3
  -- sub x22, x24, #1
  refine stR_q837l hT hlt 0xace4 (.addSubImm .W64 .SUB (.gpr 22#5) (.gpr 24#5) 0x001#12 false) 0x100bce8#64 22
    (fun _ => 4095#64) rfl (fun b => by rw [x_subi _ _ _ _ rfl rfl, (hT b).pc]; simp [(hT b).regs, h24 b])
    (fun T hT' => ?_)
  clear hT
  -- and x22, x2, x22
  refine stR_q837l hT' hlt 0xace8 (.logicalShift .W64 .AND (.gpr 22#5) (.gpr 2#5) (.gpr 22#5) .LSL 0)
    0x100bcec#64 22 (fun _ => (-S0) &&& 4095#64) rfl
    (fun b => by rw [x_andr _ _ _ _ rfl rfl rfl, (hT' b).pc]; simp [(hT' b).regs]) (fun T hT => ?_)
  clear hT'
  -- add x22, x22, x0
  refine stR_q837l hT hlt 0xacec (.addSubShift .W64 .ADD (.gpr 22#5) (.gpr 22#5) (.gpr 0#5) .LSL 0)
    0x100bcf0#64 22 (fun _ => alB S0) rfl
    (fun b => by rw [x_addr _ _ _ _ rfl rfl rfl, (hT b).pc]; simp [(hT b).regs, alB]) (fun T hT' => ?_)
  clear hT
  -- str x22, [x1, #0x398]
  have q398 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x398#64) 8 := fun b => u64_rwN_q837l (u398 b)
  refine sSt_q837l hT' hlt 0xacf0 .X64 (.gpr 22#5) (.Offset (.gpr 1#5) 0x398#64) (mallocCtxAddr + 0x398#64)
    (fun _ => alB S0) rfl (fun b => by simp [(hT' b).regs, h1 b, mallocCtxAddr]) q398
    (fun b => by simp [(hT' b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT' b).code (q398 b))
    (fun T hT => ?_)
  clear hT'
  have W1 : ∀ b, Q772.Wrote R398 (m b) ((m b).write64 (mallocCtxAddr + 0x398#64) (alB S0)) := fun b =>
    Q772.Wrote.w64_q837l _ r398_set_q837l (q398 b)
  have hT4 : ∀ b, SV (s b) (T b) 0x100bcf4#64 B ((m b).write64 (mallocCtxAddr + 0x398#64) (alB S0))
      (upd (upd (upd (upd (upd (upd (upd (upd (v b) 21#5 0#64) 8#5 214#64) 0#5 0#64) 0 S0) 2 (-S0))
        22 4095#64) 22 ((-S0) &&& 4095#64)) 22 (alB S0))
      (some (AddWithCarry64 0#64 1#64 false).2) (O b) := fun b =>
    (hT b).cast_q837l rfl rfl (by simp only [Mem.writeSized]) (fun _ => rfl)
  clear hT
  -- add x22, x22, x24, lsl #1
  refine stR_q837l hT4 hlt 0xacf4 (.addSubShift .W64 .ADD (.gpr 22#5) (.gpr 22#5) (.gpr 24#5) .LSL 1)
    0x100bcf8#64 22 (fun _ => alB S0 + 8192#64) rfl
    (fun b => by
      simp [execAddSubShift, (hT4 b).regs, (hT4 b).pc, h24 b, Q812W2.addWC_add]) (fun T hT => ?_)
  clear hT4
  -- mov x0, x22
  refine stR_q837l hT hlt 0xacf8 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 22#5) .LSL 0) 0x100bcfc#64 0
    (fun _ => alB S0 + 8192#64) rfl
    (fun b => by simp [execLogicalShift, (hT b).regs, (hT b).pc]) (fun T hT' => ?_)
  clear hT
  -- svc: brk(B0 + 8192)
  have r0' : ∀ b, (T b).regs.read 0#5 = alB S0 + 8192#64 := fun b => by rw [(hT' b).regs]; simp
  have r8' : ∀ b, (T b).regs.read 8#5 = 214#64 := fun b => by rw [(hT' b).regs]; simp
  have hkb' : ∀ b, k (T b) = execBrk (T b) := fun b => k_brk hk _ (r8' b)
  have hbT' : ∀ b, (T b).brk = S0 := fun b => by
    show (T b).os.brk = S0; rw [(hT' b).os]; exact hb b
  have hbsT' : ∀ b, (T b).brkStart = S0 := fun b => by
    show (T b).os.brkStart = S0; rw [(hT' b).os]; exact hbs b
  have hpT : ∀ b a, (T b).mem.perm a = (m false).perm a := fun b a => by
    rw [(hT' b).mem, (W1 b).perm a]
    cases b
    · rfl
    · exact (hpe a).symm
  have hGe : ∀ b, B1G (T b).mem S0 ↔ B1G (m false) S0 := fun b => by
    unfold B1G Mem.canMap
    rw [allPerm_congr_q837l (fun a => hpT b a)]
  by_cases hG : B1G (m false) S0
  · have hkS : ∀ b, k (T b) = (((((T b).setBrk (alB S0 + 8192#64)).setMem ((T b).mem.mapZero (alB S0) 8192)).setPhysMemAvail
        ((T b).physMemAvail - 8192)).writeReg64 Reg.x0 (alB S0 + 8192#64)).advancePC := fun b => by
      rw [hkb' b]
      exact brk1_ok _ (r0' b) (hbT' b) (hbsT' b) hS0 ((hGe b).mpr hG)
        (by show 8192 ≤ (T b).os.physMemAvail; rw [(hT' b).os]; exact hph b)
    refine svKB hT' hlt 0xacfc (alB S0 + 8192#64) rfl (fun b => by simp) (by simp)
      (fun b => by
        rw [hkb' b]; exact brk_ret _ (by rw [← hkb' b, hkS b, (b1o_parts _ _).2.2.2]; exact (hT' b).status))
      (fun b => by rw [hkS b]; exact (b1o_parts _ _).2.2.1)
      (fun b => by rw [hkS b, (b1o_parts _ _).2.2.2]; exact (hT' b).status) (fun T' _ hT2 => ?_)
    have Mm : ∀ b, (wrapSvcState (T b) (k (T b))).mem =
        ((m b).write64 (mallocCtxAddr + 0x398#64) (alB S0)).mapZero (alB S0) 8192 := fun b => by
      rw [wrap_eq _ _ (fun a ha => by rw [hkS b, (b1o_parts _ _).2.1]; exact mapZero_frozen ha),
        hkS b, (b1o_parts _ _).2.1, (hT' b).mem]
    have Os : ∀ b, (k (T b)).os = b1Os (O b) (alB S0) := fun b => by
      rw [hkS b, (b1o_parts _ _).1, (hT' b).os]
    have hT3 := fun b => by have := hT2 b; rw [Mm b, Os b] at this; exact this
    clear hT2
    -- cmp x22, x0
    refine stF hT3 hlt 0xad00 (.addSubShift .W64 .SUBS .xzr (.gpr 22#5) (.gpr 0#5) .LSL 0)
      0x100bd04#64 (fun _ => fsub64 (alB S0 + 8192#64) (alB S0 + 8192#64)) rfl
      (fun b => by simp [(hT3 b).regs, (hT3 b).pc, fsub64]) (fun T hT => ?_)
    clear hT3
    -- b.ne (not taken)
    refine stJ_q837l hT hlt 0xad04 (.bCond .NE 0xffffffffffffff58#64) 0x100bd08#64 rfl
      (fun b => by
        rw [Q812R3S.x_bcN _ _ _ (by rw [(hT b).fl _ rfl]; simp [ConditionHolds, Q812C.fsub64_z]),
          (hT b).pc]; rfl)
      (fun T hT' => ?_)
    clear hT
    -- ldr x0, [x1, #0x398]
    have u398' : ∀ b, U64At (((m b).write64 (mallocCtxAddr + 0x398#64) (alB S0)).mapZero (alB S0) 8192)
        (mallocCtxAddr + 0x398#64) (alB S0) := fun b => u64_mz (u64_w64_q837l (q398 b))
    refine sLd hT' hlt 0xad08 .W64 .X64 0 (.Offset (.gpr 1#5) 0x398#64) (mallocCtxAddr + 0x398#64)
      (fun _ => alB S0) rfl (fun b => by simp [(hT' b).regs, h1 b, mallocCtxAddr])
      (fun b => (Q812C.u64_read (u398' b)).2) (fun b => by simp [(Q812C.u64_read (u398' b)).1])
      (fun T hT => ?_)
    clear hT'
    -- sub x21, x22, x24
    refine stR_q837l hT hlt 0xad0c (.addSubShift .W64 .SUB (.gpr 21#5) (.gpr 22#5) (.gpr 24#5) .LSL 0)
      0x100bd10#64 21 (fun _ => alB S0 + 4096#64) rfl
      (fun b => by rw [y_subr, (hT b).pc]; simp [(hT b).regs, h24 b, sub8k]) (fun T hT' => ?_)
    clear hT
    -- mov x1, x24
    refine stR_q837l hT' hlt 0xad10 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 24#5) .LSL 0) 0x100bd14#64 1
      (fun _ => 4096#64) rfl
      (fun b => by simp [execLogicalShift, (hT' b).regs, (hT' b).pc, h24 b]) (fun T hT => ?_)
    clear hT'
    -- mov x5, #0
    refine stR_q837l hT hlt 0xad14 (.moveWide .W64 .MOVZ (.gpr 5#5) 0x0000#16 0) 0x100bd18#64 5
      (fun _ => 0#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
    clear hT
    -- mov w4, #-1
    refine stR_q837l hT' hlt 0xad18 (.moveWide .W32 .MOVN (.gpr 4#5) 0x0000#16 0) 0x100bd1c#64 4
      (fun _ => 0xffffffff#64) rfl (fun b => by rw [x_movn4', (hT' b).pc]; rfl) (fun T hT => ?_)
    clear hT'
    -- mov w3, #0x32
    refine stR_q837l hT hlt 0xad1c (.moveWide .W32 .MOVZ (.gpr 3#5) 0x0032#16 0) 0x100bd20#64 3
      (fun _ => 0x32#64) rfl (fun b => by rw [x_movz32 _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
    clear hT
    -- mov w2, #0
    refine stR_q837l hT' hlt 0xad20 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0000#16 0) 0x100bd24#64 2
      (fun _ => 0#64) rfl (fun b => by rw [x_movz32 _ _ _ rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
    clear hT'
    -- bl mmap
    refine stR_q837l hT hlt 0xad24 (.bl 0x13f0#64) 0x100d114#64 30 (fun _ => 0x100bd28#64) rfl
      (fun b => by rw [x_bl, (hT b).pc]; rfl) (fun T hT' => ?_)
    clear hT
    refine HS hG _ T (fun b i hi => ?_) (fun b => by simp) (fun b => by simp [h20 b])
      (fun b => by simp) (fun b => by simp) (fun b => by simp [h24 b])
      (fun b j h25 h30 => ?_) hT'
    · rcases bv5_le5 i hi with e | e | e | e | e | e <;> subst e <;> simp [b1A]
    · simp [hne j h25 0#5 (by decide), hne j h25 1#5 (by decide), hne j h25 2#5 (by decide),
        hne j h25 3#5 (by decide), hne j h25 4#5 (by decide), hne j h25 5#5 (by decide),
        hne j h25 8#5 (by decide), hne j h25 21#5 (by decide), hne j h25 22#5 (by decide), h30]
  · have hkF : ∀ b, k (T b) = ((T b).writeReg64 Reg.x0 S0).advancePC := fun b => by
      rw [hkb' b]
      exact brk1_fail _ (r0' b) (hbT' b) (hbsT' b) hS0 (fun h => hG ((hGe b).mp h))
    refine svKB hT' hlt 0xacfc S0 rfl (fun b => by simp) (by simp)
      (fun b => by
        rw [hkb' b]; exact brk_ret _ (by rw [← hkb' b, hkF b, (bf_parts _ _).2.2.2]; exact (hT' b).status))
      (fun b => by rw [hkF b]; exact (bf_parts _ _).2.2.1)
      (fun b => by rw [hkF b, (bf_parts _ _).2.2.2]; exact (hT' b).status) (fun T' _ hT2 => ?_)
    have Mm : ∀ b, (wrapSvcState (T b) (k (T b))).mem = (m b).write64 (mallocCtxAddr + 0x398#64) (alB S0) :=
      fun b => by
        rw [wrap_eq _ _ (fun a ha => by rw [hkF b, (bf_parts _ _).2.1]), hkF b, (bf_parts _ _).2.1,
          (hT' b).mem]
    have Os : ∀ b, (k (T b)).os = O b := fun b => by
      rw [hkF b, (bf_parts _ _).1, (hT' b).os]
    have hT3 := fun b => by have := hT2 b; rw [Mm b, Os b] at this; exact this
    clear hT2
    -- cmp x22, x0
    refine stF hT3 hlt 0xad00 (.addSubShift .W64 .SUBS .xzr (.gpr 22#5) (.gpr 0#5) .LSL 0)
      0x100bd04#64 (fun _ => fsub64 (alB S0 + 8192#64) S0) rfl
      (fun b => by simp [(hT3 b).regs, (hT3 b).pc, fsub64]) (fun T hT => ?_)
    clear hT3
    -- b.ne 0x100bc5c (taken)
    refine stJ_q837l hT hlt 0xad04 (.bCond .NE 0xffffffffffffff58#64) 0x100bc5c#64 rfl
      (fun b => by
        rw [Q812R3S.x_bcT _ _ _ (by
          rw [(hT b).fl _ rfl]; simp only [ConditionHolds, Q812C.fsub64_z]
          simp [alB_ne S0]), (hT b).pc]; rfl)
      (fun T hT' => ?_)
    clear hT
    -- add x0, x20, #0x218
    refine stR_q837l hT' hlt 0xac5c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 0x218#12 false) 0x100bc60#64
      0 (fun _ => 0x1011218#64) rfl
      (fun b => by
        rw [x_addi_q837l _ _ _ _ rfl rfl, (hT' b).pc]; simp [(hT' b).regs, h20 b])
      (fun T hT => ?_)
    clear hT'
    -- mov x2, #-1
    refine stR_q837l hT hlt 0xac60 (.moveWide .W64 .MOVN (.gpr 2#5) 0x0000#16 0) 0x100bc64#64 2
      (fun _ => 0xffffffffffffffff#64) rfl (fun b => by rw [x_movnX2, (hT b).pc]; rfl) (fun T hT' => ?_)
    clear hT
    -- ldr x1, [x0, #0x28]
    have u28' : ∀ b, U64At ((m b).write64 (mallocCtxAddr + 0x398#64) (alB S0)) (mallocCtxAddr + 0x28#64) 0#64 :=
      fun b => thr64_q837l (W1 b) (fun i hi h => by
        have := r398_toNat_q837l h; rw [ctxB_q837l 0x28 i (by omega)] at this; omega) (u28 b)
    refine sLd hT' hlt 0xac64 .W64 .X64 1 (.Offset (.gpr 0#5) 0x28#64) (mallocCtxAddr + 0x28#64)
      (fun _ => 0#64) rfl (fun b => by simp [(hT' b).regs, mallocCtxAddr])
      (fun b => (Q812C.u64_read (u28' b)).2) (fun b => by simp [(Q812C.u64_read (u28' b)).1])
      (fun T hT => ?_)
    clear hT'
    -- str x2, [x0, #0x398]
    have q398' : ∀ b, Q772.RwN ((m b).write64 (mallocCtxAddr + 0x398#64) (alB S0)) (mallocCtxAddr + 0x398#64) 8 :=
      fun b => Q772.rwN_write64_q837l _ _ (q398 b)
    refine sSt_q837l hT hlt 0xac68 .X64 (.gpr 2#5) (.Offset (.gpr 0#5) 0x398#64) (mallocCtxAddr + 0x398#64)
      (fun _ => 0xffffffffffffffff#64) rfl (fun b => by simp [(hT b).regs, mallocCtxAddr]) q398'
      (fun b => by simp [(hT b).regs])
      (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT b).code (q398' b))
      (fun T hT' => ?_)
    clear hT
    -- cbnz x1 (not taken)
    refine stJ_q837l hT' hlt 0xac6c (.cbz .W64 true (.gpr 1#5) 0xd0#64) 0x100bc70#64 rfl
      (fun b => by simp [(hT' b).regs, (hT' b).pc]) (fun T hT => ?_)
    refine HF _ T (fun b => by simp [h20 b]) (fun b => by simp [h24 b]) (fun b j h25 => ?_)
      (fun b => (hT b).cast_q837l rfl rfl (by simp only [Mem.writeSized]) (fun _ => rfl))
    simp [hne j h25 0#5 (by decide), hne j h25 1#5 (by decide), hne j h25 2#5 (by decide),
      hne j h25 8#5 (by decide), hne j h25 21#5 (by decide), hne j h25 22#5 (by decide)]

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZQ
/-!
# q812 `__malloc_alloc_meta` (Brief R): the first `brk` area path, and `SlowK`

`slowB1`: `SlowB1` (`ctx.brk = 0`): `pRun`, `b1Run`; a failed `brk` goes on through `mTail`; a
successful one through `mmapFxRun` (the `MAP_FIXED` guard page) and `b1Ok`. `slowK_all`: every
`SlowK` from `slowK_of`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem vmIn {i : Nat} (hi : i < 8) : InVmlock (vmlockAddr + BitVec.ofNat 64 i) := by
  unfold InVmlock InRange
  rw [Q772.toNat_add_of vmlockAddr i (by show 0x1011e20 + i < 2 ^ 64; omega)]
  have : vmlockAddr.toNat = 0x1011e20 := rfl
  omega

theorem vmWi {i : Nat} (hi : i < 8) : InWritableImage (vmlockAddr + BitVec.ofNat 64 i) := by
  unfold InWritableImage InRange; right
  rw [Q772.toNat_add_of vmlockAddr i (by show 0x1011e20 + i < 2 ^ 64; omega)]
  have : vmlockAddr.toNat = 0x1011e20 := rfl
  have : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  omega

theorem rd32z {m : Memory} {a : BitVec 64}
    (h : ∀ i, i < 4 → m.read8 (a + BitVec.ofNat 64 i) = 0#8) : m.read32 a = 0#32 := by
  unfold Mem.read32
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  rfl

theorem allPerm_of {m : Memory} {p : Option Perm → Bool} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → p (m.perm (a + BitVec.ofNat 64 i)) = true) → m.allPerm p a n = true
  | 0, _, _ => by simp [Mem.allPerm]
  | n + 1, a, h => by
    simp only [Mem.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of n (a + 1#64) (fun i hi => ?_)⟩
    rw [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega]
    exact h (i + 1) (by omega)

section
variable {env : HeapEnv}

set_option maxHeartbeats 4000000 in
theorem slowB1 {k : State → State} (hk : KernelOk k) : ∀ p s, SlowB1 k env p s := by
  intro p s c hinit hring hc0 hav hcb0 T hT
  have hsi := c.si_q837l
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  have h80 := c.sp80_q837l
  have hstk := (c.stk_q837l false).1
  have hsp48 := (c.stk_q837l false).2.1
  unfold allocMetaStack at hstk
  have hBn : (fB (s false).sp).toNat = (s false).sp.toNat - 0x50 := fB_nat_q837l h80
  have hmb := c.mb_q837l
  have w50 : ∀ a, InRange (fB (s false).sp) 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold InRange at h; unfold Win; rw [hBn] at h; omega
  have w50' : ∀ a, Win (s false).sp 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; omega
  have w60 : ∀ a, Win (fB (s false).sp) 0x60 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; rw [hBn] at h; omega
  have winRw : ∀ b a, Win (s false).sp 336 a → IsRw (s b).mem a := fun b a h => (c.w336Rw_q837l b h).1
  have winNI : ∀ a, Win (s false).sp 336 a → ¬ InImage a := fun a h => (c.w336Rw_q837l false h).2
  have hms : metaShort p.st 1 = true := by simp [metaShort, hring, hc0]
  have hctx := fun b => (hmb b).1.1
  have hVV : VV0 s p.st.availMetaCount = fun b =>
      upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount) := rfl
  have hBo : (fB (s false).sp).toNat + 0x50 < 2 ^ 64 := by rw [hBn]; omega
  have hfi : ∀ y, InRange (fB (s false).sp) 0x50 y → ¬ InImage y := fun y hy => winNI y (w50 y hy)
  have pgI : ∀ i, i < 8 → InImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have pgW : ∀ i, i < 8 → InWritableImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InWritableImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; right; simp; omega
  have ctxI : ∀ c0, c0 + 8 ≤ 0x3a0 → ∀ i, i < 8 →
      InImage (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := fun c0 hc i hi =>
    ctx_image_q837l (ctx_word_q837l c0 i (by omega))
  have hpgF : ∀ b, U64At (fM (s b) (fB (s false).sp)) 0x1010fa8#64 4096#64 := fun b =>
    keepF64i_q837l c b pgI (pg_bytes_q837l ((hmb b).2.2.2.2.2.2.2.2.2.2.2.2)
      (fun i hi => (c.eok b).2.1 _ (pgW i hi)))
  have u28F : ∀ b, U64At (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x28#64) 0#64 := fun b => by
    have := ctxF_q837l c b (c0 := 0x28) (by omega) (hctx b).2.2.2.2.2.2.1
    rwa [hav] at this
  have rM : ∀ b (x y : BitVec 64), (∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) →
      U64At (fM (s b) (fB (s false).sp)) x y →
      U64At (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)) x y :=
    fun b x y hx h => rM1_u64_q837l (by omega) (fun o ho => fM_rwN_q837l c b o ho) hfi hx h
  have W0 : ∀ b, Q772.Wrote (Win (s false).sp 336) (s b).mem
      (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)) := fun b =>
    ((fM_wrote_q837l c b).mono_q837l w50').trans_q837l ((rM1_wrote_q837l hBo (fun o ho => fM_rwN_q837l c b o ho)).mono_q837l w50)
  -- the break
  obtain ⟨hma, hav', hbc⟩ := i13 hcb0
  have hbrk := fun b => (hmb b).1.2.2.2.2.2
  have hph : ∀ b, 8192 ≤ (s b).os.physMemAvail := fun b => by
    have := (c.short_q837l b hms).1; unfold CpuState.physMemAvail at this; omega
  have e3 : PURE_MMAP_MIN_ADDR = 65536 := rfl
  rw [e3] at i10
  have u398F : ∀ b, U64At (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp))
      (mallocCtxAddr + 0x398#64) 0#64 := fun b => by
    have := rM b _ _ (ctxI 0x398 (by omega))
      (ctxF_q837l c b (c0 := 0x398) (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    rwa [hcb0] at this
  have q398 : ∀ b, Q772.RwN (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
      (fB (s false).sp)) (mallocCtxAddr + 0x398#64) 8 := fun b => u64_rwN_q837l (u398F b)
  have hne : ∀ (j : BitVec 5), 25 ≤ j.toNat → ∀ d : BitVec 5, d.toNat < 25 → j ≠ d :=
    fun j hj d hd e => by subst e; omega
  have vv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 →
      VV0 s p.st.availMetaCount b j = (s b).regs.read j := fun b j h1 h2 h3 => by
    show upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5 _ j = _
    rw [uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1]
    exact fR_hi_q837l _ _ _ j h1 h2 h3
  -- `0x100bc10` to `0x100bc34`
  refine pRun_q837l (B := fB (s false).sp) hT (fun b => c.hlt_q837l b) c.hal_q837l (by omega)
    (fun b o ho => fM_rwN_q837l c b o ho) hfi (fun b => by simp [upd]) hpgF u28F
    (fun T1 v1 h1' h24' hhi1 hT1 => ?_)
  have h20 : ∀ b, v1 b 20#5 = 0x1011000#64 := fun b => by
    rw [hhi1 b 20#5 (by decide) (by decide)]; simp [upd, fR]
  refine b1Run (S0 := p.st.brkStart) hk hT1 (fun b => c.hlt_q837l b) h1' h20 h24' u398F
    (fun b => rM b _ _ (ctxI 0x28 (by omega)) (u28F b))
    (fun b => (hbrk b).1.trans hbc) (fun b => (hbrk b).2) i10 hph
    (fun a => ((W0 false).perm a).trans ((c.low.2.2.2.2.1 a).trans ((W0 true).perm a).symm))
    (fun v0 T2 g20 g24 ghi hT2 => ?_) (fun hG v0 T2 gA g30 g20 g21 g22 g24 ghi hT2 => ?_)
  · -- a failed `brk`: on through the `mmap` branch
    have W2 : ∀ b, Q772.Wrote R398 (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
        (fB (s false).sp)) (((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
        (fB (s false).sp)).write64 (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).write64
        (mallocCtxAddr + 0x398#64) 0xffffffffffffffff#64) := fun b =>
      (Q772.Wrote.w64_q837l _ r398_set_q837l (q398 b)).trans_q837l
        (Q772.Wrote.w64_q837l _ r398_set_q837l (Q772.rwN_write64_q837l _ _ (q398 b)))
    refine mTail_q837l hk c hinit hring hc0 hav hVV hT2
      (fun b => ((W0 b).mono_q837l (fun a h => Or.inl h)).trans_q837l ((W2 b).mono_q837l (fun a h => Or.inr h)))
      (fun b y hy => (W2 b).rd y (fun h => hfi y hy (r398_img_q837l h)))
      (fun b => u64_w64_q837l (Q772.rwN_write64_q837l _ _ (q398 b))) g20 g24
      (fun b j h25 h29 h30 => ?_)
    rw [ghi b j h25, hhi1 b j (by omega) (hne j h25 24#5 (by decide))]
    exact vv b j (by omega) h29 h30
  · -- a successful `brk`: the guard page, then the tail
    obtain ⟨g1, g2, g3⟩ := hG
    have e1 : BRK_GUARD_GAP = 1048576 := rfl
    have e2 : USER_VA_LIMIT = 2 ^ 48 := rfl
    rw [e1, e2] at g2
    have hn := alB_nat_q837l p.st.brkStart
    have hal : (alB p.st.brkStart).toNat % 4096 = 0 := by omega
    have hpn0 : ∀ b (i : Nat), i < 8192 → (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
        (fB (s false).sp)).perm (alB p.st.brkStart + BitVec.ofNat 64 i) = none := fun b i hi => by
      have hcm : (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
          (fB (s false).sp)).canMap (alB p.st.brkStart) (8192 + BRK_GUARD_GAP) = true := by
        cases b
        · exact g3
        · show Mem.allPerm _ _ (alB p.st.brkStart) _ = true
          rw [← allPerm_congr_q837l (fun a => ((W0 false).perm a).trans
            ((c.low.2.2.2.2.1 a).trans ((W0 true).perm a).symm))]
          exact g3
      exact canMap_none_q837l hcm (by rw [e1]; omega)
    have W2 : ∀ b, Q772.Wrote R398 (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
        (fB (s false).sp)) ((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b)
        (fB (s false).sp)).write64 (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)) := fun b =>
      Q772.Wrote.w64_q837l _ r398_set_q837l (q398 b)
    -- bytes mapped at entry keep their cells through the break's `mapZero`
    have keep3 : ∀ b y, IsRw (s b).mem y →
        ((((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero (alB p.st.brkStart) 8192).cells y =
        ((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).cells y) ∧
        IsRw ((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)) y := fun b y h => by
      have hr : IsRw ((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)) y :=
        Q772.isRw_congr_q837l ⟨((W2 b).perm y).trans ((W0 b).perm y), ((W2 b).vm y).trans ((W0 b).vm y)⟩ h
      exact ⟨mz_mapped (by rw [hr.1]; rfl), hr⟩
    have rw3 : ∀ b y, IsRw (s b).mem y → IsRw ((((rM1 (fM (s b) (fB (s false).sp))
        (VV0 s p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero (alB p.st.brkStart) 8192)) y :=
      fun b y h => cells_isRw (keep3 b y h).1 (keep3 b y h).2
    -- the window is off the new range
    have hD : ∀ a, Win (fB (s false).sp) 0x60 a → ¬ (a - alB p.st.brkStart).toNat < 4096 := fun a ha h => by
      obtain ⟨i, hi, e⟩ := inR_cases_q837l (sub_inR_q837l (n := 8192) (by omega) (by omega) : InRange (alB p.st.brkStart) 8192 a)
        (by omega)
      have hrw := (W0 false).isRw_q837l (winRw false a (w60 a ha))
      have := hrw.1; rw [e, hpn0 false i hi] at this; cases this
    refine mmapFxRun (av := b1A p.st.brkStart) hk hT2 (fun b => c.hlt_q837l b) c.hal_q837l (by rw [hBn]; omega)
      (fun i hi w => winNI _ (w60 _ w) (Q812CF4.vmlock_img (vmIn (by omega))))
      (by rw [hBn]; omega) (fun b a ha => rw3 b a (winRw b a (w60 a ha)))
      (fun b => rd32z (fun i hi => ?_))
      (fun b i hi => rw3 b _ ((c.eok b).2.1 _ (vmWi (by omega))))
      gA g30 rfl rfl (by simp [b1A, upd] <;> decide) (by simp [b1A, upd] <;> decide) (by simp [b1A, upd] <;> decide)
      hal (by show 65536 ≤ (alB p.st.brkStart).toNat; omega)
      (by show (alB p.st.brkStart).toNat + 4096 ≤ 2 ^ 48; omega)
      (fun b => allPerm_of 4096 _ (fun i hi => ?_)) hD
      (fun T3 U M UW hUo MW hT3 => ?_)
    · have hvi := vmIn (i := i) (by omega)
      have hrw := (c.eok b).2.1 _ (vmWi (i := i) (by omega))
      show ((((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero (alB p.st.brkStart) 8192)).read8 (vmlockAddr + BitVec.ofNat 64 i) = 0#8
      rw [Mem.read8, (keep3 b _ hrw).1, ← Mem.read8,
        (W2 b).rd _ (fun h => by
          have := r398_toNat_q837l h
          have e : (vmlockAddr + BitVec.ofNat 64 i).toNat = 0x1011e20 + i := by
            rw [toNat_add_ofNat_q837l _ _ (by show 0x1011e20 + i < 2 ^ 64; omega)]; rfl
          omega),
        (W0 b).rd _ (fun w => winNI _ w (Q812CF4.vmlock_img hvi))]
      exact (c.eok b).2.2 _ hvi
    · have hp : ((((rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero (alB p.st.brkStart) 8192)).perm
          (alB p.st.brkStart + BitVec.ofNat 64 i) = some Perm.rw := by
        unfold Mem.perm
        rw [mz_cells_in_q837l (by rw [(W2 b).perm]; exact hpn0 b i (by omega))
          (by rw [show alB p.st.brkStart + BitVec.ofNat 64 i - alB p.st.brkStart = BitVec.ofNat 64 i by
            bv_omega]; simp; omega)]
      exact (congrArg (fun o : Option Perm => !o.frozen) hp).trans rfl
    · refine b1Ok_q837l hk c hinit hring hc0 hav hcb0 ⟨g1, by rw [e1, e2]; exact g2, g3⟩ (U := fun b => (U b).mem)
        UW MW g20 g21 g22 g24 (fun b j h25 h29 h30 => ?_) hT3
      rw [ghi b j h25 h30, hhi1 b j (by omega) (hne j h25 24#5 (by decide))]
      exact vv b j (by omega) h29 h30

end

theorem slowK_all {k : State → State} (hk : KernelOk k) {env : HeapEnv} :
    ∀ p s, SlowK k env p s :=
  slowK_of_q837l hk (fun p s => slowB1 hk p s)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZR
/-!
# q812 `__malloc_alloc_meta` (Brief R): the first call's initialization, straight-line pieces

The code from `0x100bb88` (the `initDone = 0` branch): seed `[sp+0x48] := (sp+0x48)·0x41c64e6d`,
walk the `auxv` vector `libc.auxv` (`x19 = 16 i`), on every `AT_RANDOM` (key 25) entry
`memcpy(sp+0x48, val+8, 8)`, at the terminating key 0 `ctx.secret := [sp+0x48]`,
`ctx.init_done := 1`, `ldp x21, x22`, back to `0x100bb48`.

* `initPro`: `0x100bb88` to the loop head `0x100bbd8` (`x19 = 0`, `x0 = auxv`);
* `keyStep`: the loop head with key `K` at `auxv + x19`: `K = 0` to `0x100bbec`, `K = 25` to
  `0x100bbb8`, otherwise `x19 += 16` and back to `0x100bbd8`;
* `randPre`: `0x100bbb8` to the `bl memcpy` (at `0x100d670`, `x30 = 0x100bbd0`,
  `x0 = sp+0x48`, `x1 = val+8`, `x2 = 8`);
* `randPost`: `0x100bbd0` (after `memcpy`) to the loop head with `x19 += 16`;
* `initExit`: `0x100bbec` to `0x100bb48`.

All are generic in the memory and the registers; the loop (with `memOk.memcpy` per `AT_RANDOM`
entry) and the rest of the call after `0x100bb48` remain.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sBc sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {s E : Bool → State}

/-- `0x100bb88` to the loop head `0x100bbd8`. -/
theorem initPro {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) 0x100bb88#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0)
    (hfr : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (ax : Bool → BitVec 64)
    (hax : ∀ b, U64At (iM (m b) (v b) B) 0x1010f80#64 (ax b))
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100bbd8#64 B (iM (m b) (v b) B)
      (iV (v b) B (ax b)) (ps b) (O b)) → TR k s T Q) :
    TR k s S Q := by
  have e28 : B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 0x28 := by rw [BitVec.add_assoc]; rfl
  -- mov x1, #0x4e6d
  refine stR_q837l hS hlt 0xab88 (.moveWide .W64 .MOVZ (.gpr 1#5) 0x4e6d#16 0) 0x100bb8c#64 1
    (fun _ => 0x4e6d#64) rfl (fun b => by simp [execMoveWide, (hS b).pc]) (fun T hT => ?_)
  -- stp x21, x22, [sp, #0x20]
  refine stStp hT hlt hal 0xab8c 21#5 22#5 0x20#64 0x100bb90#64 rfl (fun b => hfr b 0x20 (by omega))
    (fun b => by rw [e28]; exact hfr b 0x28 (by omega)) (fun T hT' => ?_)
  clear hT
  -- add x21, sp, #0x48
  refine stR_q837l hT' hlt 0xab90 (.addSubImm .W64 .ADD (.gpr 21#5) .sp 0x48#12 false) 0x100bb94#64 21
    (fun _ => B + 0x48#64) rfl
    (fun b => by simp [execAddSubImm, (hT' b).sp, (hT' b).pc, Q812W2.addWC_add])
    (fun T hT => ?_)
  clear hT'
  -- movk x1, #0x41c6, lsl #16
  refine stR_q837l hT hlt 0xab94 (.moveWide .W64 .MOVK (.gpr 1#5) 0x41c6#16 16) 0x100bb98#64 1
    (fun _ => 0x41c64e6d#64) rfl (fun b => by simp [execMoveWide, (hT b).regs, (hT b).pc])
    (fun T hT' => ?_)
  clear hT
  -- nop
  refine stJ_q837l hT' hlt 0xab98 .nop 0x100bb9c#64 rfl (fun b => by rw [x_nop, (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  -- adr x0, libc
  refine stR_q837l hT hlt 0xab9c (.adr false (.gpr 0#5) 0x53dc#64) 0x100bba0#64 0 (fun _ => 0x1010f78#64) rfl
    (fun b => by rw [x_adr _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- mov x19, #0
  refine stR_q837l hT' hlt 0xaba0 (.moveWide .W64 .MOVZ (.gpr 19#5) 0#16 0) 0x100bba4#64 19
    (fun _ => 0#64) rfl (fun b => by simp [execMoveWide, (hT' b).pc]) (fun T hT => ?_)
  clear hT'
  -- mul x1, x21, x1
  refine stR_q837l hT hlt 0xaba4 (.dataProc3 .W64 .MADD (.gpr 1#5) (.gpr 21#5) (.gpr 1#5) .xzr) 0x100bba8#64 1
    (fun _ => iSeed B) rfl
    (fun b => by
      rw [x_madd _ _ _ _ rfl rfl rfl, (hT b).pc]; simp [(hT b).regs, iSeed])
    (fun T hT' => ?_)
  clear hT
  -- mov x22, x0
  refine stR_q837l hT' hlt 0xaba8 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 0#5) .LSL 0) 0x100bbac#64 22
    (fun _ => 0x1010f78#64) rfl
    (fun b => by simp [execLogicalShift, (hT' b).regs, (hT' b).pc]) (fun T hT => ?_)
  clear hT'
  -- str x1, [sp, #0x48]
  refine stStr hT hlt hal 0xabac 1#5 0x48#64 0x100bbb0#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (hfr b 0x48 (by omega)))) (fun T hT' => ?_)
  clear hT
  have hM : ∀ b, (((m b).write64 (B + 0x20#64) (upd (v b) 1#5 0x4e6d#64 21#5)).write64
      (B + 0x20#64 + 8#64) (upd (v b) 1#5 0x4e6d#64 22#5)).write64 (B + 0x48#64)
      (upd (upd (upd (upd (upd (upd (upd (v b) 1#5 0x4e6d#64) 21#5 (B + 0x48#64)) 1#5
        0x41c64e6d#64) 0#5 0x1010f78#64) 19#5 0#64) 1#5 (iSeed B)) 22#5 0x1010f78#64 1#5) =
      iM (m b) (v b) B := fun b => by simp [iM]
  have hT1 := fun b => (hT' b).cast_q837l rfl rfl (hM b) (fun _ => rfl)
  clear hT'
  -- ldr x0, [x0, #8]
  refine sLd hT1 hlt 0xabb0 .W64 .X64 0 (.Offset (.gpr 0#5) 8#64) 0x1010f80#64
    ax rfl (fun b => by simp [(hT1 b).regs])
    (fun b => (Q812C.u64_read (hax b)).2) (fun b => by simp [(Q812C.u64_read (hax b)).1])
    (fun T hT => ?_)
  clear hT1
  -- b 0x100bbd8
  refine stJ_q837l hT hlt 0xabb4 (.b 0x24#64) 0x100bbd8#64 rfl
    (fun b => by rw [x_b_q837l, (hT b).pc]; rfl) (fun T hT' => ?_)
  exact H T hT'

/-- The loop head: load the key at `auxv + x19`, compare with 25, branch. -/
theorem keyStep {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) 0x100bbd8#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat)
    (A I K : BitVec 64) (h0 : ∀ b, v b 0#5 = A) (h19 : ∀ b, v b 19#5 = I)
    (hKr : ∀ b, (m b).canRead (A + I) 8 = true) (hK : ∀ b, (m b).read64 (A + I) = K)
    (H0 : K = 0#64 → ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100bbec#64 B (m b)
      (upd (v b) 1#5 K) (some (fsub64 K 0x19#64)) (O b)) → TR k s T Q)
    (H25 : K = 0x19#64 → ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100bbb8#64 B (m b)
      (upd (v b) 1#5 K) (some (fsub64 K 0x19#64)) (O b)) → TR k s T Q)
    (HN : K ≠ 0#64 → K ≠ 0x19#64 → ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100bbd8#64 B (m b)
      (upd (upd (v b) 1#5 K) 19#5 (I + 0x10#64)) (some (fsub64 K 0x19#64)) (O b)) →
      TR k s T Q) :
    TR k s S Q := by
  -- ldr x1, [x0, x19]
  refine sLd hS hlt 0xabd8 .W64 .X64 1 (.RegOffset (.gpr 0#5) (.gpr 19#5) .UXTX 0) (A + I)
    (fun _ => K) rfl (fun b => by simp [(hS b).regs, h0 b, h19 b])
    hKr (fun b => by simp [hK b])
    (fun T hT => ?_)
  -- cmp x1, #0x19
  refine stF hT hlt 0xabdc (.addSubImm .W64 .SUBS .xzr (.gpr 1#5) 0x019#12 false) 0x100bbe0#64
    (fun _ => fsub64 K 0x19#64) rfl (fun b => by simp [(hT b).regs, (hT b).pc, fsub64])
    (fun T hT' => ?_)
  clear hT
  by_cases hK0 : K = 0#64
  · -- cbz x1 (taken)
    refine stJ_q837l hT' hlt 0xabe0 (.cbz .W64 false (.gpr 1#5) 0xc#64) 0x100bbec#64 rfl
      (fun b => by simp [(hT' b).regs, (hT' b).pc, hK0]) (fun T hT => ?_)
    exact H0 hK0 T hT
  -- cbz x1 (not taken)
  refine stJ_q837l hT' hlt 0xabe0 (.cbz .W64 false (.gpr 1#5) 0xc#64) 0x100bbe4#64 rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, hK0]) (fun T hT => ?_)
  clear hT'
  by_cases h25 : K = 0x19#64
  · -- b.ne (not taken)
    refine stJ_q837l hT hlt 0xabe4 (.bCond .NE 0xfffffffffffffff0#64) 0x100bbe8#64 rfl
      (fun b => by
        rw [Q812R3S.x_bcN _ _ _ (by rw [(hT b).fl _ rfl]; simp [ConditionHolds, Q812C.fsub64_z, h25]),
          (hT b).pc]; rfl)
      (fun T hT' => ?_)
    -- b 0x100bbb8
    refine stJ_q837l hT' hlt 0xabe8 (.b 0xffffffffffffffd0#64) 0x100bbb8#64 rfl
      (fun b => by rw [x_b_q837l, (hT' b).pc]; rfl) (fun T hT => ?_)
    exact H25 h25 T hT
  -- b.ne (taken)
  refine stJ_q837l hT hlt 0xabe4 (.bCond .NE 0xfffffffffffffff0#64) 0x100bbd4#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcT _ _ _ (by rw [(hT b).fl _ rfl]; simp [ConditionHolds, Q812C.fsub64_z, h25]),
        (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  -- add x19, x19, #0x10
  refine stR_q837l hT' hlt 0xabd4 (.addSubImm .W64 .ADD (.gpr 19#5) (.gpr 19#5) 0x010#12 false) 0x100bbd8#64
    19 (fun _ => I + 0x10#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT' b).pc]; simp [(hT' b).regs, h19 b])
    (fun T hT => ?_)
  exact HN hK0 h25 T hT

/-- `0x100bbb8` to the `bl memcpy`: `memcpy(D, R + 8, 8)` with `R` the `AT_RANDOM` value at
`auxv + x19 + 8` and `D = x21`. -/
theorem randPre {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) 0x100bbb8#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat)
    (A I R : BitVec 64) (h0 : ∀ b, v b 0#5 = A) (h19 : ∀ b, v b 19#5 = I)
    (hRr : ∀ b, (m b).canRead (A + I + 8#64) 8 = true) (hR : ∀ b, (m b).read64 (A + I + 8#64) = R)
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100d670#64 B (m b)
      (upd (upd (upd (upd (upd (upd (v b) 1#5 (A + I)) 2#5 8#64) 0#5 (v b 21#5)) 1#5 R) 1#5
        (R + 8#64)) 30#5 0x100bbd0#64) (ps b) (O b)) → TR k s T Q) :
    TR k s S Q := by
  -- add x1, x0, x19
  refine stR_q837l hS hlt 0xabb8 (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 0#5) (.gpr 19#5) .LSL 0)
    0x100bbbc#64 1 (fun _ => A + I) rfl
    (fun b => by simp [execAddSubShift, (hS b).regs, (hS b).pc, h0 b, h19 b, Q812W2.addWC_add])
    (fun T hT => ?_)
  -- mov x2, #8
  refine stR_q837l hT hlt 0xabbc (.moveWide .W64 .MOVZ (.gpr 2#5) 0x0008#16 0) 0x100bbc0#64 2
    (fun _ => 8#64) rfl (fun b => by simp [execMoveWide, (hT b).pc]) (fun T hT' => ?_)
  clear hT
  -- mov x0, x21
  refine stR_q837l hT' hlt 0xabc0 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0) 0x100bbc4#64 0
    (fun b => v b 21#5) rfl
    (fun b => by simp [execLogicalShift, (hT' b).regs, (hT' b).pc]) (fun T hT => ?_)
  clear hT'
  -- ldr x1, [x1, #8]
  refine sLd hT hlt 0xabc4 .W64 .X64 1 (.Offset (.gpr 1#5) 8#64) (A + I + 8#64)
    (fun _ => R) rfl (fun b => by simp [(hT b).regs])
    hRr (fun b => by simp [hR b])
    (fun T hT' => ?_)
  clear hT
  -- add x1, x1, x2
  refine stR_q837l hT' hlt 0xabc8 (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 2#5) .LSL 0)
    0x100bbcc#64 1 (fun _ => R + 8#64) rfl
    (fun b => by simp [execAddSubShift, (hT' b).regs, (hT' b).pc, Q812W2.addWC_add])
    (fun T hT => ?_)
  clear hT'
  -- bl memcpy
  refine stR_q837l hT hlt 0xabcc (.bl 0x1aa4#64) 0x100d670#64 30 (fun _ => 0x100bbd0#64) rfl
    (fun b => by rw [x_bl, (hT b).pc]; rfl) (fun T hT' => ?_)
  exact H T hT'

/-- After `memcpy` (`0x100bbd0`): reload `auxv` from `libc` (`x22`), `x19 += 16`, the loop head. -/
theorem randPost {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) 0x100bbd0#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat)
    (I : BitVec 64) (ax : Bool → BitVec 64) (h22 : ∀ b, v b 22#5 = 0x1010f78#64)
    (h19 : ∀ b, v b 19#5 = I)
    (hax : ∀ b, U64At (m b) 0x1010f80#64 (ax b))
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100bbd8#64 B (m b)
      (upd (upd (v b) 0#5 (ax b)) 19#5 (I + 0x10#64)) (ps b) (O b)) → TR k s T Q) :
    TR k s S Q := by
  -- ldr x0, [x22, #8]
  refine sLd hS hlt 0xabd0 .W64 .X64 0 (.Offset (.gpr 22#5) 8#64) 0x1010f80#64
    ax rfl (fun b => by simp [(hS b).regs, h22 b])
    (fun b => (Q812C.u64_read (hax b)).2) (fun b => by simp [(Q812C.u64_read (hax b)).1])
    (fun T hT => ?_)
  -- add x19, x19, #0x10
  refine stR_q837l hT hlt 0xabd4 (.addSubImm .W64 .ADD (.gpr 19#5) (.gpr 19#5) 0x010#12 false) 0x100bbd8#64
    19 (fun _ => I + 0x10#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT b).pc]; simp [(hT b).regs, h19 b])
    (fun T hT' => ?_)
  exact H T hT'

/-- `0x100bbec` (key 0) to `0x100bb48`. -/
theorem initExit {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) 0x100bbec#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0)
    (h20 : ∀ b, v b 20#5 = 0x1011000#64)
    (hfr : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (hc0 : ∀ b, Q772.RwN (m b) mallocCtxAddr 8)
    (hc8 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 8#64) 4)
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100bb48#64 B (xM (m b) B)
      (upd (upd (upd (upd (upd (v b) 0#5 0x1011218#64) 1#5 1#64) 2#5 ((m b).read64 (B + 0x48#64)))
        21#5 ((xM (m b) B).read64 (B + 0x20#64))) 22#5 ((xM (m b) B).read64 (B + 0x20#64 + 8#64)))
      (ps b) (O b)) → TR k s T Q) :
    TR k s S Q := by
  have e28 : B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 0x28 := by rw [BitVec.add_assoc]; rfl
  -- add x0, x20, #0x218
  refine stR_q837l hS hlt 0xabec (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 0x218#12 false) 0x100bbf0#64
    0 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).pc]; simp [(hS b).regs, h20 b])
    (fun T hT => ?_)
  -- mov w1, #1
  refine stR_q837l hT hlt 0xabf0 (.moveWide .W32 .MOVZ (.gpr 1#5) 0x0001#16 0) 0x100bbf4#64 1
    (fun _ => 1#64) rfl (fun b => by simp [execMoveWide, (hT b).pc]) (fun T hT' => ?_)
  clear hT
  -- ldr x2, [sp, #0x48]
  refine stLdrSp hT' hlt hal 0xabf4 2#5 0x48#64 0x100bbf8#64 rfl (fun b => hfr b 0x48 (by omega))
    (fun T hT => ?_)
  clear hT'
  -- str x2, [x20, #0x218]
  refine sSt_q837l hT hlt 0xabf8 .X64 (.gpr 2#5) (.Offset (.gpr 20#5) 0x218#64) mallocCtxAddr
    (fun b => (m b).read64 (B + 0x48#64)) rfl (fun b => by simp [(hT b).regs, h20 b, mallocCtxAddr])
    hc0 (fun b => by simp [(hT b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT b).code (hc0 b))
    (fun T hT' => ?_)
  clear hT
  have hc8' : ∀ b, Q772.RwN ((m b).writeSized .X64 mallocCtxAddr ((m b).read64 (B + 0x48#64)))
      (mallocCtxAddr + 8#64) 4 := fun b => by
    simp only [Mem.writeSized]; exact Q772.rwN_write64_q837l _ _ (hc8 b)
  -- str w1, [x0, #8]
  refine sSt_q837l hT' hlt 0xabfc .W32 (.gpr 1#5) (.Offset (.gpr 0#5) 8#64) (mallocCtxAddr + 8#64)
    (fun _ => 1#64) rfl (fun b => by simp [(hT' b).regs, mallocCtxAddr]) hc8'
    (fun b => by simp [(hT' b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write32 _ (hT' b).code (hc8' b))
    (fun T hT => ?_)
  clear hT'
  have hrw : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (xM (m b) B) (B + BitVec.ofNat 64 o) 8 := fun b o ho => by
    unfold xM; simp only [Mem.writeSized]
    exact Q772.rwN_write32 _ _ (Q772.rwN_write64_q837l _ _ (hfr b o ho))
  -- ldp x21, x22, [sp, #0x20]
  refine stLdp (m := fun b => xM (m b) B) hT hlt hal 0xac00 21 22 0x20#64 0x100bc04#64 rfl
    (fun b => hrw b 0x20 (by omega)) (fun b => by rw [e28]; exact hrw b 0x28 (by omega))
    (fun T hT' => ?_)
  clear hT
  -- b 0x100bb48
  refine stJ_q837l hT' hlt 0xac04 (.b 0xffffffffffffff44#64) 0x100bb48#64 rfl
    (fun b => by rw [x_b_q837l, (hT' b).pc]; rfl) (fun T hT => ?_)
  exact H T hT

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZS
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `memcpy` of the `AT_RANDOM` seed

`randCall`: the `bl memcpy` at `0x100bbcc` (state at `0x100d670`, `x0 = D`, `x1 = Rp`, `x2 = 8`,
`x30 = 0x100bbd0`) through `ChachaPolyCt.memOk`'s `memcpy` contract. The call's secrets are the
registers and bytes that differ between the two runs (`dSec`), so the contract's `LowEq`
precondition holds by definition; the public-argument clauses are the equal `x0`–`x2`, `x30`.
The continuation gets the contract's postcondition for each run.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem lowEq_dSec {u₁ u₂ : State} (hp : ∀ a, u₁.mem.perm a = u₂.mem.perm a)
    (hv : ∀ a, u₁.mem.vmMeta a = u₂.mem.vmMeta a) (hsp : u₁.sp = u₂.sp) (hpc : u₁.pc = u₂.pc)
    (htp : u₁.tpidrEl0 = u₂.tpidrEl0) (hfp : u₁.fpsr = u₂.fpsr) (hd : u₁.dit = u₂.dit)
    (hex : u₁.exclFails = u₂.exclFails) (hst : u₁.status = u₂.status)
    (hos : Arm64Ct.OsLowEq u₁.os u₂.os) : Arm64Ct.LowEq (dSec u₁ u₂) u₁ u₂ :=
  ⟨fun i h => Classical.not_not.mp h, fun i h => Classical.not_not.mp h,
    fun i h => Classical.not_not.mp h, fun h => absurd trivial h, hp, hv,
    fun a h => Classical.not_not.mp h, hsp, hpc, htp, hfp, hd, hex, hst, hos⟩

/-- A run entered at `s b` whose stack pointer stays above `B` does not stop below `B`. -/
theorem nstopB {s : State} {B : BitVec 64} (hlt : B.toNat < s.sp.toNat) :
    Arm64Ct.OuterStop InMain (Arm64Ct.NStop InMain s) B := by
  intro u hu hr
  rcases hu with ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · right; rw [h1]; exact hlt
  · rw [hr] at h1; cases h1
  · rw [hr] at h1; cases h1
  · right; omega
  · left; exact h

theorem bbd0_site : (0x100bbd0#64 : BitVec 64) ∈ returnSites memcpyAddr := by decide +kernel

section
variable {s : Bool → State}

/-- `memcpy(D, Rp, 8)` at `0x100d670`, returning to `0x100bbd0`. -/
theorem randCall {k : State → State} (hk : KernelOk k) {Q : (Bool → State) → Prop}
    {S : Bool → State} {B lo D Rp : BitVec 64}
    (hpc : ∀ b, (S b).pc = 0x100d670#64) (hrun : ∀ b, (S b).status = .Running)
    (hsp : ∀ b, (S b).sp = B) (hal : B.toNat % 16 = 0) (hdit : ∀ b, (S b).dit = true)
    (hld : ∀ b, ImageLoaded (S b)) (hok : ∀ b, EnvOk (S b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat)
    (h0 : ∀ b, (S b).regs.read 0 = D) (h1 : ∀ b, (S b).regs.read 1 = Rp)
    (h2 : ∀ b, (S b).regs.read 2 = 8#64) (h30 : ∀ b, (S b).regs.read 30 = 0x100bbd0#64)
    (hperm : ∀ a, (S false).mem.perm a = (S true).mem.perm a)
    (hvm : ∀ a, (S false).mem.vmMeta a = (S true).mem.vmMeta a)
    (htp : (S false).tpidrEl0 = (S true).tpidrEl0) (hfp : (S false).fpsr = (S true).fpsr)
    (hex : (S false).exclFails = (S true).exclFails)
    (hos : Arm64Ct.OsLowEq (S false).os (S true).os)
    (hin : ∀ b a, InBuf (Rp, 8) a → IsReadable (S b).mem a)
    (hout : ∀ b a, InBuf (D, 8) a → IsRw (S b).mem a)
    (hRp : Rp.toNat + 8 ≤ 2 ^ 64) (hD : D.toNat + 8 ≤ 2 ^ 64)
    (hnsb : ∀ a, InBuf (Rp, 8) a ∨ InBuf (D, 8) a → ¬ stackBelow lo B a)
    (hnf : ∀ a, InBuf (D, 8) a → ¬ FrozenStatic a)
    (hstk : ∀ b, StackOk lo 256 (S b))
    (hdis : BufDisjoint (D, 8) (Rp, 8))
    (H : ∀ U : Bool → State, (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (copySecOut (cArgs S lo D Rp) (S false)) (U false) (U true) →
      (∀ b, EnvKept (S b) (U b) ∧ (U b).dit = (S b).dit ∧
        PlainPost lo (copyShape (cArgs S lo D Rp)) (S b) (U b) ∧
        (U b).regs.read 0 = D ∧ readBytes (U b).mem D 8 = readBytes (S b).mem Rp 8) →
      TR k s U Q) :
    TR k s S Q := by
  have hc' := (memOk k hk).memcpy
  unfold PlainCall ChachaPolyCt.CtCall Arm64Ct.CtCall at hc'
  refine Arm64Ct.treach_call hc' (cArgs S lo D Rp) (fun b => hpc b) hrun hld
    (fun b => ?_) (fun b => ⟨hok b, hdit b, by rw [hsp b]; exact hal, by rw [h30 b]; exact bbd0_site,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hdis⟩)
    (lowEq_dSec hperm hvm (by rw [hsp, hsp]) (by rw [hpc, hpc]) htp hfp (by rw [hdit, hdit]) hex
      (by rw [hrun, hrun]) hos)
    (fun b => by rw [hsp b]; exact nstopB (hlt b))
    (fun w U _ hil hlow hpost => H U hil hlow (fun b => ⟨(hpost b).1, (hpost b).2.1, (hpost b).2.2.1,
      (hpost b).2.2.2⟩))
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpc b, h30 b] at h; exact absurd h (by decide)
    · rw [hrun b] at h; cases h
    · rw [hrun b] at h; cases h
  · refine ⟨fun i hi _ => ?_, fun j hj => by
      exfalso; simp only [copyShape, cArgs, List.length_cons, List.length_nil] at hj; omega⟩
    simp only [copyShape, cArgs, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp [copyShape, cArgs]; exact h0 b
    · simp [copyShape, cArgs]; exact h1 b
    · simp [copyShape, cArgs, len64]; exact h2 b
  · simp [copyShape, cArgs]
  · simp [copyShape, cArgs]
  · simp [copyShape, cArgs]
  · intro i hi hreg
    have hi' : i.toNat < 3 := hi
    have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by
      have := i.isLt; bv_omega
    rcases this with rfl | rfl | rfl
    · exact hreg (by show (S false).regs.read 0#5 = (S true).regs.read 0#5; exact (h0 false).trans (h0 true).symm)
    · exact hreg (by show (S false).regs.read 1#5 = (S true).regs.read 1#5; exact (h1 false).trans (h1 true).symm)
    · exact hreg (by show (S false).regs.read 2#5 = (S true).regs.read 2#5; exact (h2 false).trans (h2 true).symm)
  · intro hreg
    exact hreg (by show (S false).regs.read 30 = (S true).regs.read 30; rw [h30, h30])
  · intro x hx
    simp [copyShape, cArgs] at hx
    rcases hx with rfl | rfl
    · exact ⟨by show (8 : Nat) < 2 ^ 64; decide, by simpa using hRp⟩
    · exact ⟨by show (8 : Nat) < 2 ^ 64; decide, by simpa using hD⟩
  · intro x hx a ha
    simp [copyShape, cArgs] at hx; subst hx; exact hin b a ha
  · intro x hx a ha
    simp [copyShape, cArgs] at hx; subst hx; exact hout b a ha
  · intro x hx a ha
    rw [hsp b]
    simp [copyShape, cArgs] at hx
    rcases hx with rfl | rfl
    · exact hnsb a (Or.inl ha)
    · exact hnsb a (Or.inr ha)
  · intro x hx a ha
    simp [copyShape, cArgs] at hx; subst hx; exact hnf a ha
  · exact hstk b

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZT
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `auxv` walk of the first call

`LI … i T`: the state `T` at the loop head `0x100bbd8` after `i` entries (`x19 = 16 i`,
`x0 = auxv`, `x20`–`x29` fixed, memory as `M0` off the seed slot `[B+0x48, B+0x50)` and the
stack below `B`, permissions and VM metadata as `M0`, the seed slot equal in both runs).
`loopRun`: from `LI 0` to `LI n` (`n` the number of entries before the terminating key 0),
each `AT_RANDOM` entry through `randPre`, `randCall` (`memOk.memcpy`) and `randPost`, every other
entry through `keyStep`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

attribute [local simp] upd

theorem readable_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsReadable m a) :
    IsReadable m' a := by
  refine ⟨by rw [h.1]; exact hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨⟨p0, hp0, -⟩, h2⟩ := hm
  unfold Mem.perm at hp hp0
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hp hp0 hv h2 <;> simp at hp0
  rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hp hv <;> simp at hp hv
  simp only [] at h2 ⊢
  rw [hv]; exact h2

theorem rd64_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 8 → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    m'.read64 a = m.read64 a := by
  unfold Mem.read64
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem loaded_congr {u u' : State} (h : u'.mem = u.mem) (hl : ImageLoaded u) : ImageLoaded u' := by
  unfold ImageLoaded at *; rw [h]; exact hl

theorem ofNat16 (i : Nat) : BitVec.ofNat 64 (16 * i) + 0x10#64 = BitVec.ofNat 64 (16 * (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem LI.sv {T : Bool → State} {B lo A : BitVec 64} {M0 : Bool → Memory}
    {w : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState} {VL : Bool → BitVec 5 → BitVec 64}
    {E31 : Prop} {i : Nat} (h : LI T B lo A M0 w O VL E31 i) (b : Bool) :
    SV (T b) (T b) 0x100bbd8#64 B (T b).mem (fun j => (T b).regs.read j) none (T b).os :=
  ⟨h.pc b, h.sp b, rfl, fun _ => rfl, (fun _ h => by cases h), rfl, h.run b, h.dit b, rfl, rfl, rfl,
    rfl, Q772.code_of_loaded (h.ld b)⟩

section
variable {s : Bool → State}

/-- The walk from entry `0` to the terminating entry `n`. -/
theorem loopRun {k : State → State} (hk : KernelOk k) {Q : (Bool → State) → Prop}
    {B lo A : BitVec 64} {M0 : Bool → Memory} {w : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState} {VL : Bool → BitVec 5 → BitVec 64} {E31 : Prop} (n : Nat)
    (K V : Nat → BitVec 64)
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0)
    (hw20 : ∀ b, w b 20#5 = 0x1011000#64) (hw21 : ∀ b, w b 21#5 = B + 0x48#64)
    (hw22 : ∀ b, w b 22#5 = 0x1010f78#64)
    (hMp : ∀ a, (M0 false).perm a = (M0 true).perm a)
    (hMv : ∀ a, (M0 false).vmMeta a = (M0 true).vmMeta a)
    (hOs : Arm64Ct.OsLowEq (O false) (O true))
    (hOk : ∀ b, EnvOk { (s b) with mem := M0 b, tpidrEl0 := tpAddr })
    (hvlF : ∀ a, InVmlock a → ¬ (InRange (B + 0x48#64) 8 a ∨ stackBelow lo B a))
    (hax : ∀ b, U64At (M0 b) 0x1010f80#64 A)
    (haxF : ∀ j, j < 8 → ¬ (InRange (B + 0x48#64) 8 (0x1010f80#64 + BitVec.ofNat 64 j) ∨
      stackBelow lo B (0x1010f80#64 + BitVec.ofNat 64 j)))
    (hK : ∀ b i, i ≤ n → (M0 b).read64 (A + BitVec.ofNat 64 (16 * i)) = K i)
    (hKr : ∀ b i, i ≤ n → ∀ j, j < 8 →
      IsReadable (M0 b) (A + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) ∧
      ¬ (InRange (B + 0x48#64) 8 (A + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) ∨
        stackBelow lo B (A + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j)))
    (hnz : ∀ i, i < n → K i ≠ 0#64)
    (hV : ∀ b i, i < n → K i = 0x19#64 → (M0 b).read64 (A + BitVec.ofNat 64 (16 * i) + 8#64) = V i)
    (hVr : ∀ b i, i < n → K i = 0x19#64 → ∀ j, j < 8 →
      IsReadable (M0 b) (A + BitVec.ofNat 64 (16 * i) + 8#64 + BitVec.ofNat 64 j) ∧
      ¬ (InRange (B + 0x48#64) 8 (A + BitVec.ofNat 64 (16 * i) + 8#64 + BitVec.ofNat 64 j) ∨
        stackBelow lo B (A + BitVec.ofNat 64 (16 * i) + 8#64 + BitVec.ofNat 64 j)))
    (hR : ∀ i, i < n → K i = 0x19#64 →
      (V i + 8#64).toNat + 8 ≤ 2 ^ 64 ∧ BufDisjoint (B + 0x48#64, 8) (V i + 8#64, 8) ∧
      ∀ a, InBuf (V i + 8#64, 8) a → ¬ stackBelow lo B a ∧ ¬ InRange (B + 0x48#64) 8 a ∧
        (∀ b, IsReadable (M0 b) a) ∧ (M0 false).read8 a = (M0 true).read8 a)
    (hD : (B + 0x48#64).toNat + 8 ≤ 2 ^ 64)
    (hDrw : ∀ b a, InBuf (B + 0x48#64, 8) a → IsRw (M0 b) a)
    (hDF : ∀ a, InBuf (B + 0x48#64, 8) a → ¬ FrozenStatic a ∧ ¬ stackBelow lo B a)
    (hstk : lo.toNat + 256 ≤ B.toNat ∧ B.toNat ≤ 2 ^ 48 ∧
      ∀ b a, stackBelow lo B a → IsRw (M0 b) a ∧ ¬ InImage a)
    (Hfin : ∀ T, LI T B lo A M0 w O VL E31 n → TR k s T Q) :
    ∀ r i T, i + r = n → LI T B lo A M0 w O VL E31 i → TR k s T Q := by
  intro r
  induction r with
  | zero => intro i T hi h; rw [Nat.add_zero] at hi; subst hi; exact Hfin T h
  | succ r ih =>
  intro i T hi h
  have hin : i < n := by omega
  have hF : ∀ b a, ¬ (InRange (B + 0x48#64) 8 a ∨ stackBelow lo B a) →
      (T b).mem.read8 a = (M0 b).read8 a := h.rd
  -- the key
  have hKT : ∀ b, (T b).mem.read64 (A + BitVec.ofNat 64 (16 * i)) = K i := fun b => by
    rw [rd64_congr (fun j hj => hF b _ (hKr b i (Nat.le_of_lt hin) j hj).2)]; exact hK b i (Nat.le_of_lt hin)
  have hKTr : ∀ b, (T b).mem.canRead (A + BitVec.ofNat 64 (16 * i)) 8 = true := fun b =>
    Q812C.canRead_of 8 _ (fun j hj => readable_congr (h.pv b _) (hKr b i (Nat.le_of_lt hin) j hj).1)
  refine keyStep (E := T) (fun b => h.sv b) hlt A (BitVec.ofNat 64 (16 * i)) (K i)
    (fun b => h.r0 b) (fun b => h.r19 b) hKTr hKT
    (fun h0 => absurd h0 (hnz i hin)) (fun h25 T1 hT1 => ?_) (fun _ _ T1 hT1 => ?_)
  rotate_left
  · -- not AT_RANDOM
    refine ih (i + 1) T1 (by omega)
      ⟨fun b => (hT1 b).pc, fun b => (hT1 b).sp, fun b => (hT1 b).status, fun b => (hT1 b).dit,
        fun b => loaded_congr (hT1 b).mem (h.ld b), fun b => ?_, fun b => ?_, fun b j h1 h2 => ?_,
        fun b a => by rw [(hT1 b).mem]; exact h.pv b a, fun b a ha => by rw [(hT1 b).mem]; exact h.rd b a ha,
        fun j hj => by rw [(hT1 false).mem, (hT1 true).mem]; exact h.seed j hj,
        fun b => by rw [(hT1 b).os]; exact h.os b, fun b => by rw [(hT1 b).tp]; exact h.tp b,
        by rw [(hT1 false).fpsr, (hT1 true).fpsr]; exact h.xfp,
        by rw [(hT1 false).excl, (hT1 true).excl]; exact h.xex,
        fun b j h1 h2 => by rw [(hT1 b).vregs]; exact h.vl b j h1 h2,
        fun e => by rw [(hT1 false).regs, (hT1 true).regs]; simp; exact h.r31 e⟩
    · rw [(hT1 b).regs]; simp [h.r0 b]
    · rw [(hT1 b).regs]; simp [ofNat16]
    · rw [(hT1 b).regs]
      have e1 : j ≠ 1#5 := fun e => by subst e; simp at h1
      have e19 : j ≠ 19#5 := fun e => by subst e; simp at h1
      simp [e1, e19, h.rhi b j h1 h2]
  -- AT_RANDOM: memcpy(B + 0x48, V i + 8, 8)
  have hVT : ∀ b, (T b).mem.read64 (A + BitVec.ofNat 64 (16 * i) + 8#64) = V i := fun b => by
    rw [rd64_congr (fun j hj => hF b _ (hVr b i hin h25 j hj).2)]; exact hV b i hin h25
  have hVTr : ∀ b, (T b).mem.canRead (A + BitVec.ofNat 64 (16 * i) + 8#64) 8 = true := fun b =>
    Q812C.canRead_of 8 _ (fun j hj => readable_congr (h.pv b _) (hVr b i hin h25 j hj).1)
  have hT1' : ∀ b, SV (T b) (T1 b) 0x100bbb8#64 B (T b).mem
      (upd (fun j => (T b).regs.read j) 1#5 (K i)) none (T b).os := fun b => (hT1 b).weak
  obtain ⟨hR1, hR2, hR3⟩ := hR i hin h25
  refine randPre (E := T) hT1' hlt A (BitVec.ofNat 64 (16 * i)) (V i)
    (fun b => by simp [h.r0 b]) (fun b => by simp [h.r19 b]) hVTr hVT (fun T2 hT2 => ?_)
  have r21 : ∀ b, (T b).regs.read 21#5 = B + 0x48#64 := fun b => (h.rhi b 21 (by decide) (by decide)).trans (hw21 b)
  refine randCall hk (S := T2) (lo := lo) (D := B + 0x48#64) (Rp := V i + 8#64)
    (fun b => (hT2 b).pc) (fun b => (hT2 b).status) (fun b => (hT2 b).sp) hal (fun b => (hT2 b).dit)
    (fun b => loaded_congr (hT2 b).mem (h.ld b))
    (fun b => ?_) hlt
    (fun b => by rw [(hT2 b).regs]; simp [r21 b]) (fun b => by rw [(hT2 b).regs]; simp)
    (fun b => by rw [(hT2 b).regs]; simp) (fun b => by rw [(hT2 b).regs]; simp)
    (fun a => by rw [(hT2 false).mem, (hT2 true).mem, (h.pv false a).1, (h.pv true a).1]; exact hMp a)
    (fun a => by rw [(hT2 false).mem, (hT2 true).mem, (h.pv false a).2, (h.pv true a).2]; exact hMv a)
    (by rw [(hT2 false).tp, (hT2 true).tp, h.tp, h.tp])
    (by rw [(hT2 false).fpsr, (hT2 true).fpsr]; exact h.xfp)
    (by rw [(hT2 false).excl, (hT2 true).excl]; exact h.xex)
    (by rw [(hT2 false).os, (hT2 true).os, h.os, h.os]; exact hOs)
    (fun b a ha => by rw [(hT2 b).mem]; exact readable_congr (h.pv b a) ((hR3 a ha).2.2.1 b))
    (fun b a ha => by rw [(hT2 b).mem]; exact Q772.isRw_congr_q837l (h.pv b a) (hDrw b a ha))
    hR1 hD
    (fun a ha => by
      rcases ha with ha | ha
      · exact (hR3 a ha).1
      · exact (hDF a ha).2)
    (fun a ha => (hDF a ha).1)
    (fun b => ⟨by rw [(hT2 b).sp]; exact hstk.1, by rw [(hT2 b).sp]; exact hstk.2.1, fun a ha => by
      rw [(hT2 b).sp] at ha; rw [(hT2 b).mem]
      exact ⟨Q772.isRw_congr_q837l (h.pv b a) (hstk.2.2 b a ha).1, (hstk.2.2 b a ha).2⟩⟩)
    hR2 (fun U hUl hUlow hU => ?_)
  · -- EnvOk at the call
    have := hOk b
    refine ⟨by rw [(hT2 b).tp, h.tp b], fun a ha => ?_, fun a ha => ?_⟩
    · rw [(hT2 b).mem]; exact Q772.isRw_congr_q837l (h.pv b a) (this.2.1 a ha)
    · rw [(hT2 b).mem, hF b a (hvlF a ha)]; exact this.2.2 a ha
  -- after memcpy
  have hAb : ∀ b, AbiReturn (T2 b) (U b) := fun b => (hU b).2.2.1.1
  have hMf := fun b => (hU b).2.2.1.2.1
  have hPk := fun b => (hU b).2.2.1.2.2.1
  have hUos : ∀ b, (U b).os = (T2 b).os := fun b => (hU b).2.2.1.2.2.2.1
  have hUtp : ∀ b, (U b).tpidrEl0 = (T2 b).tpidrEl0 := fun b => (hU b).2.2.1.2.2.2.2.1
  have hUc : ∀ b, readBytes (U b).mem (B + 0x48#64) 8 = readBytes (T2 b).mem (V i + 8#64) 8 :=
    fun b => (hU b).2.2.2.2
  have hUr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≤ 29 → (U b).regs.read j = (T b).regs.read j :=
    fun b j h1 h2 => by
      rw [(hAb b).2.2.2.1 j h1 h2, (hT2 b).regs]
      have e0 : j ≠ 0#5 := fun e => by subst e; simp at h1
      have e1 : j ≠ 1#5 := fun e => by subst e; simp at h1
      have e2 : j ≠ 2#5 := fun e => by subst e; simp at h1
      have e30 : j ≠ 30#5 := fun e => by subst e; simp at h2
      simp [e0, e1, e2, e30]
  have hUsv : ∀ b, SV (U b) (U b) 0x100bbd0#64 B (U b).mem (fun j => (U b).regs.read j) none (U b).os :=
    fun b => ⟨by rw [(hAb b).2.1, (hT2 b).regs]; simp, by rw [(hAb b).2.2.1, (hT2 b).sp],
      rfl, fun _ => rfl, (fun _ h => by cases h), rfl, (hAb b).1, by rw [(hU b).2.1, (hT2 b).dit], rfl, rfl,
      rfl, rfl, Q772.code_of_loaded (hUl b)⟩
  have hUF : ∀ b a, ¬ (InRange (B + 0x48#64) 8 a ∨ stackBelow lo B a) →
      (U b).mem.read8 a = (M0 b).read8 a := fun b a ha => by
    have := (hMf b a (fun hh => ha (by
      rcases hh with ⟨x, hx, hxa⟩ | hs
      · simp [copyShape, cArgs] at hx; subst hx; exact Or.inl hxa
      · rw [(hT2 b).sp] at hs; exact Or.inr hs))).2.2
    rw [this, (hT2 b).mem]; exact hF b a ha
  have hUpv : ∀ b a, (U b).mem.perm a = (M0 b).perm a ∧ (U b).mem.vmMeta a = (M0 b).vmMeta a :=
    fun b a => by
      obtain ⟨p1, p2⟩ := hPk b a trivial
      rw [p1, p2, (hT2 b).mem]; exact h.pv b a
  refine randPost (E := U) hUsv hlt (BitVec.ofNat 64 (16 * i)) (fun _ => A)
    (fun b => (hUr b 22 (by decide) (by decide)).trans ((h.rhi b 22 (by decide) (by decide)).trans (hw22 b)))
    (fun b => (hUr b 19 (by decide) (by decide)).trans (h.r19 b))
    (fun b => bytes_tr (fun x _ => (hUpv b x).1) (fun x => (hUpv b x).2)
      (fun j hj => hUF b _ (haxF j (by simpa [leBytes64] using hj))) (hax b))
    (fun T3 hT3 => ?_)
  refine ih (i + 1) T3 (by omega)
    ⟨fun b => (hT3 b).pc, fun b => (hT3 b).sp, fun b => (hT3 b).status, fun b => (hT3 b).dit,
      fun b => loaded_congr (hT3 b).mem (hUl b), fun b => ?_, fun b => ?_, fun b j h1 h2 => ?_,
      fun b a => by rw [(hT3 b).mem]; exact hUpv b a, fun b a ha => by rw [(hT3 b).mem]; exact hUF b a ha,
      fun j hj => ?_,
      fun b => by rw [(hT3 b).os, hUos b, (hT2 b).os, h.os b],
      fun b => by rw [(hT3 b).tp, hUtp b, (hT2 b).tp, h.tp b],
      by rw [(hT3 false).fpsr, (hT3 true).fpsr]; exact hUlow.2.2.2.2.2.2.2.2.2.2.1,
      by rw [(hT3 false).excl, (hT3 true).excl]; exact hUlow.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun b j h1 h2 => by rw [(hT3 b).vregs, (hAb b).2.2.2.2 j h1 h2, (hT2 b).vregs]; exact h.vl b j h1 h2,
      fun e => by
        have h2 : (T2 false).regs.read 31 = (T2 true).regs.read 31 := by
          rw [(hT2 false).regs, (hT2 true).regs]; simp; exact h.r31 e
        have hU := hUlow.1 31 (by
          simp only [copySecOut, cArgs, Arm64Ct.Secrets.afterCall, Arm64Ct.Secrets.minusMem, dSec, not_or]
          exact ⟨fun hne => hne h2, by decide⟩)
        rw [(hT3 false).regs, (hT3 true).regs]; simp; exact hU⟩
  · rw [(hT3 b).regs]; simp
  · rw [(hT3 b).regs]; simp [ofNat16]
  · rw [(hT3 b).regs]
    have e0 : j ≠ 0#5 := fun e => by subst e; simp at h1
    have e19 : j ≠ 19#5 := fun e => by subst e; simp at h1
    simp [e0, e19, hUr b j (by omega) h2, h.rhi b j h1 h2]
  · -- the seed slot: the AT_RANDOM bytes, equal in both runs
    have hb : ∀ b, (U b).mem.read8 (B + 0x48#64 + BitVec.ofNat 64 j) =
        (M0 b).read8 (V i + 8#64 + BitVec.ofNat 64 j) := fun b => by
      have e := congrArg (fun l => l[j]?) (hUc b)
      simp only [readBytes, List.getElem?_map, List.getElem?_range hj, Option.map_some] at e
      have e' := Option.some.inj e
      rw [e', (hT2 b).mem]
      have hin : InBuf (V i + 8#64, 8) (V i + 8#64 + BitVec.ofNat 64 j) := by
        unfold InBuf InRange; dsimp only
        rw [toNat_add_ofNat_q837l (V i + 8#64) j (by omega)]; omega
      exact hF b _ (fun hh => by
        rcases hh with hh | hh
        · exact (hR3 _ hin).2.1 hh
        · exact (hR3 _ hin).1 hh)
    rw [(hT3 false).mem, (hT3 true).mem, hb false, hb true]
    have hin : InBuf (V i + 8#64, 8) (V i + 8#64 + BitVec.ofNat 64 j) := by
      unfold InBuf InRange; dsimp only
      rw [toNat_add_ofNat_q837l (V i + 8#64) j (by omega)]; omega
    exact (hR3 _ hin).2.2.2

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZU
/-!
# q812 `__malloc_alloc_meta` (Brief R): the first call's initialization up to `0x100bb48`

`initRun`: from `InitK`'s state at `0x100bb88` (`initDone = 0`) through `initPro`, the `auxv`
walk `loopRun` (the vector and its `AT_RANDOM` seed from `MStart`, off `others` by `HeapEnvOk`,
so off the stack and public) and the exit (`keyStep` at the terminating key 0, `initExit`) to
`0x100bb48` with `ctx.secret := [B+0x48]` and `ctx.init_done := 1` (memory `xM`).
`rd64_readLe`, `u64_rd`: `read64` against `readLe` and `U64At`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

attribute [local simp] upd

theorem or8 (x : Nat) (y : BitVec 8) : x <<< 8 ||| y.toNat = x * 256 + y.toNat := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem rd64_readLe (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  simp only [readLe, Mem.read64, BitVec.toNat_append, BitVec.add_assoc, BitVec.add_zero,
    BitVec.reduceAdd, or8]
  omega

theorem rd64_ofNat (m : Memory) (a : BitVec 64) : m.read64 a = BitVec.ofNat 64 (readLe m a 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [rd64_readLe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← rd64_readLe]; exact BitVec.isLt _)]

theorem readLe_lt (m : Memory) (a : BitVec 64) : readLe m a 8 < 2 ^ 64 := by
  rw [← rd64_readLe]; exact BitVec.isLt _

theorem u64_rd (m : Memory) (a : BitVec 64) (h : Q772.RwN m a 8) : U64At m a (m.read64 a) := by
  intro i hi
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine ⟨h i hi8, ?_⟩
  have b0 := (m.read8 (a + 0#64)).isLt
  have b1 := (m.read8 (a + 1#64)).isLt
  have b2 := (m.read8 (a + 2#64)).isLt
  have b3 := (m.read8 (a + 3#64)).isLt
  have b4 := (m.read8 (a + 4#64)).isLt
  have b5 := (m.read8 (a + 5#64)).isLt
  have b6 := (m.read8 (a + 6#64)).isLt
  have b7 := (m.read8 (a + 7#64)).isLt
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [leBytes64, Mem.read64, BitVec.extractLsb'_toNat, BitVec.toNat_append, or8,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.shiftRight_eq_div_pow]
    omega

theorem ofNat_ne0 {x : Nat} (h : x ≠ 0) (hx : x < 2 ^ 64) : BitVec.ofNat 64 x ≠ 0#64 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact h this

theorem ofNat_inj25 {x : Nat} (hx : x < 2 ^ 64) (h : BitVec.ofNat 64 x = 0x19#64) : x = 25 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact this

theorem libc8_img (j : Nat) (hj : j < 8) : InImage (0x1010f80#64 + BitVec.ofNat 64 j) := by
  unfold InImage InRange
  rw [toNat_add_ofNat_q837l _ _ (by show 0x1010f80 + j < 2 ^ 64; omega)]
  show 0x1000000 ≤ 0x1010f80 + j ∧ 0x1010f80 + j < 0x1000000 + 0x12000
  omega

theorem libc8_wi (j : Nat) (hj : j < 8) : InWritableImage (0x1010f80#64 + BitVec.ofNat 64 j) := by
  unfold InWritableImage InRange; right
  rw [toNat_add_ofNat_q837l _ _ (by show 0x1010f80 + j < 2 ^ 64; omega)]
  have : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  have h2 : (0x1010f80#64 : BitVec 64).toNat = 0x1010f80 := rfl
  rw [this, h2]; omega

theorem ctx_hs {o i : Nat} (h : o + i < 0x3a0) :
    HeapStatic (mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := Or.inl (ctx_word_q837l o i h)

theorem iLw {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Q772.Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InGot x)
    (hf : ∀ r ∈ scriptImg.segments, r.perm.frozen = true → ∀ i, i < r.bytes.length →
      ¬ A (r.start + BitVec.ofNat 64 i)) : ImageLoaded s' := by
  have mr : ∀ x, s.mem.metaReadable x = true → s'.mem.metaReadable x = true := by
    intro x hx
    have hp := w.perm x
    have hv := w.vm x
    unfold Mem.metaReadable at hx ⊢
    unfold Mem.perm at hp
    unfold Mem.vmMeta at hv
    rcases h1 : s.mem.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
      rcases h2 : s'.mem.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
      rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
    simp only [] at hx
    rw [hv]; exact hx
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    exact ⟨(w.perm _).trans a, mr _ b, (w.rd _ (hf r hr hfr i hi)).trans c⟩
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, mr _ b, (w.rd _ fun ha => hA _ ha ?_).trans c⟩
    have hi' : i < 0x68 := hi
    unfold InGot
    rw [Q772.toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩

theorem iLo {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Q772.Wrote A s.mem s'.mem) (hg : ∀ x, A x → ¬ InGot x) (hrw : ∀ x, A x → IsRw s.mem x) :
    ImageLoaded s' := by
  refine iLw h w hg (fun r hr hfr i hi ha => ?_)
  have hp := (h.1 r hr hfr i hi).1
  rw [(hrw _ ha).1] at hp
  have e : r.perm = Perm.rw := (Option.some.inj hp).symm
  rw [e] at hfr
  exact absurd hfr (by decide)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- `0x100bb88` to `0x100bb48`: the `auxv` walk. -/
theorem initRun {k : State → State} (hk : KernelOk k) {Q : (Bool → State) → Prop}
    (c : AC env p s) (h0 : p.st.initDone = 0) (T : Bool → State)
    (hT : ∀ b, SV (s b) (T b) 0x100bb88#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (fR (s b) (fB (s false).sp) 0#64) none (s b).os)
    (Hpost : ∀ (A : BitVec 64) (n : Nat) (Tn Tf : Bool → State),
      LI Tn (fB (s false).sp) p.stackLo A (M0I s (fB (s false).sp))
        (fun b => iV (fR (s b) (fB (s false).sp) 0#64) (fB (s false).sp) A) (fun b => (s b).os)
        (fun b j => ((s b).vregs.read j).extractLsb' 0 64) (¬ p.sec.regs 31) n →
      (∀ b, SV (Tn b) (Tf b) 0x100bb48#64 (fB (s false).sp) (xM (Tn b).mem (fB (s false).sp))
        (upd (upd (upd (upd (upd (upd (fun j => (Tn b).regs.read j) 1#5 0#64) 0#5 0x1011218#64) 1#5 1#64)
          2#5 ((Tn b).mem.read64 (fB (s false).sp + 0x48#64))) 21#5
          ((xM (Tn b).mem (fB (s false).sp)).read64 (fB (s false).sp + 0x20#64))) 22#5
          ((xM (Tn b).mem (fB (s false).sp)).read64 (fB (s false).sp + 0x20#64 + 8#64)))
        (some (fsub64 0#64 0x19#64)) (Tn b).os) → TR k s Tf Q) :
    TR k s T Q := by
  have h80 := c.sp80_q837l
  have hal := c.al false
  have hstk0 := (c.stk_q837l false)
  have hlo : p.stackLo.toNat + 336 ≤ (s false).sp.toNat := by
    have := hstk0.1; unfold allocMetaStack at this; omega
  have hsp48 : (s false).sp.toNat ≤ 2 ^ 48 := hstk0.2.1
  have hBn : (fB (s false).sp).toNat = (s false).sp.toNat - 0x50 := fB_nat_q837l h80
  generalize hB : fB (s false).sp = B at hT Hpost hBn
  have hsp : ∀ b, (s b).sp = (s false).sp := c.sp
  have hlt : ∀ b, B.toNat < (s b).sp.toNat := fun b => by rw [hsp b]; omega
  have hB16 : B.toNat % 16 = 0 := by omega
  have hD48 : (B + 0x48#64).toNat = B.toNat + 0x48 := toNat_add_ofNat_q837l B 0x48 (by omega)
  -- the footprint lies in the caller's stack, hence in `others`
  have hFo : ∀ b a, (InRange (B + 0x48#64) 8 a ∨ stackBelow p.stackLo B a) → env.others a :=
    fun b a h => (c.sec b).2.2 a (by
      rw [hsp b]; unfold stackBelow
      rcases h with h | h
      · unfold InRange at h; rw [hD48] at h; omega
      · unfold stackBelow at h; omega)
  have hFi : ∀ a, (InRange (B + 0x48#64) 8 a ∨ stackBelow p.stackLo B a) → ¬ InImage a :=
    fun a h => env.others_offImage a (hFo false a h)
  have hWo : ∀ b a, Win (s false).sp 0x50 a → env.others a := fun b a h => c.winOth b h
  -- the memory at the loop head
  have st : ∀ o, o + 8 ≤ 0x50 → Q772.InSet (Win (s false).sp 0x50) (B + BitVec.ofNat 64 o) 8 :=
    fun o ho => by rw [← hB]; exact win50_set_q837l h80 o ho
  have r : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (s b).mem (B + BitVec.ofNat 64 o) 8 :=
    fun b o ho => by rw [← hB]; exact win50 h80 (fun a h => c.winRw b h) o ho
  have e28 : B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 0x28 := by rw [BitVec.add_assoc]; rfl
  have W2 : ∀ b, Q772.Wrote (Win (s false).sp 0x50) (s b).mem
      (((fM (s b) B).write64 (B + 0x20#64) ((fR (s b) B 0#64) 21#5)).write64 (B + 0x20#64 + 8#64)
        ((fR (s b) B 0#64) 22#5)) := fun b => by
    have wA := fM_wrote_q837l c b
    rw [hB] at wA
    have w1 := wA.trans_q837l (Q772.Wrote.w64_q837l ((fR (s b) B 0#64) 21#5) (st 0x20 (by omega))
      (wA.rwN (r b 0x20 (by omega))))
    exact w1.trans_q837l (Q772.Wrote.w64_q837l (a := B + 0x20#64 + 8#64) ((fR (s b) B 0#64) 22#5)
      (by rw [e28]; exact st 0x28 (by omega)) (by rw [e28]; exact w1.rwN (r b 0x28 (by omega))))
  have W0 : ∀ b, Q772.Wrote (Win (s false).sp 0x50) (s b).mem (M0I s B b) := fun b =>
    (W2 b).trans_q837l (Q772.Wrote.w64_q837l (iSeed B) (st 0x48 (by omega)) ((W2 b).rwN (r b 0x48 (by omega))))
  have hnsec : ∀ a, ¬ env.others a → ¬ p.sec.mem a := fun a ho hs => by
    rcases (c.sec false).1 a hs with ⟨e, he, -⟩ | h
    · rw [((c.mb_q837l false).2.2.2.2.1 h0).1] at he; cases he
    · exact ho h
  have hbyte : ∀ b a, ¬ env.others a → (M0I s B b).read8 a = (s false).mem.read8 a := fun b a ho => by
    rw [(W0 b).rd a (fun w => ho (hWo b a w))]
    cases b
    · rfl
    · exact (c.low.2.2.2.2.2.2.1 a (hnsec a ho)).symm
  have hpv : ∀ b a, (M0I s B b).perm a = (s false).mem.perm a ∧
      (M0I s B b).vmMeta a = (s false).mem.vmMeta a := fun b a => by
    rw [(W0 b).perm, (W0 b).vm]
    cases b
    · exact ⟨rfl, rfl⟩
    · exact ⟨(c.low.2.2.2.2.1 a).symm, (c.low.2.2.2.2.2.1 a).symm⟩
  -- MStart
  obtain ⟨hL, hEnv, auxv, pairs, hA8, hlen, hpr, hz, hrd, -, hrnd⟩ := (c.mb_q837l false).2.2.2.2.1 h0
  have hlen' : 16 * (pairs.length + 1) + auxv.toNat ≤ 2 ^ 48 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
  have hnz0 : ∀ i < pairs.length, readLe (s false).mem (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0 :=
    fun i hi => by rw [(hpr i hi).1]; exact (hpr i hi).2.2
  have hoff : ∀ a, InRange auxv (16 * (pairs.length + 1)) a → ¬ env.others a :=
    (hEnv.1.2 auxv pairs.length 0 hA8 hnz0).1
  have hAx : ∀ x, x < 16 * (pairs.length + 1) → (auxv + BitVec.ofNat 64 x).toNat = auxv.toNat + x :=
    fun x hx => toNat_add_ofNat_q837l auxv x (by omega)
  have hAin : ∀ x, x < 16 * (pairs.length + 1) → InRange auxv (16 * (pairs.length + 1)) (auxv + BitVec.ofNat 64 x) :=
    fun x hx => by unfold InRange; rw [hAx x hx]; omega
  have hadd : ∀ x y : Nat, auxv + BitVec.ofNat 64 x + BitVec.ofNat 64 y = auxv + BitVec.ofNat 64 (x + y) :=
    fun x y => add_ofNat_add_q837l auxv x y
  have e8 : ∀ i, auxv + BitVec.ofNat 64 (16 * i) + 8#64 = auxv + BitVec.ofNat 64 (16 * i + 8) :=
    fun i => add_ofNat_add_q837l auxv (16 * i) 8
  -- the keys and values
  let K : Nat → BitVec 64 := fun i => BitVec.ofNat 64 (readLe (s false).mem (auxv + BitVec.ofNat 64 (16 * i)) 8)
  let V : Nat → BitVec 64 := fun i =>
    BitVec.ofNat 64 (readLe (s false).mem (auxv + BitVec.ofNat 64 (16 * i) + 8#64) 8)
  have rdM : ∀ b x, (∀ j, j < 8 → ¬ env.others (x + BitVec.ofNat 64 j)) →
      (M0I s B b).read64 x = BitVec.ofNat 64 (readLe (s false).mem x 8) := fun b x hx => by
    rw [rd64_congr (fun j hj => hbyte b _ (hx j hj)), rd64_ofNat]
  have hKr : ∀ b i, i ≤ pairs.length → ∀ j, j < 8 →
      IsReadable (M0I s B b) (auxv + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) ∧
      ¬ (InRange (B + 0x48#64) 8 (auxv + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) ∨
        stackBelow p.stackLo B (auxv + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j)) :=
    fun b i hi j hj => by
      rw [hadd]
      exact ⟨readable_congr (hpv b _) (hrd _ (by omega)),
        fun h => hoff _ (hAin _ (by omega)) (hFo b _ h)⟩
  have hVr : ∀ b i, i < pairs.length → K i = 0x19#64 → ∀ j, j < 8 →
      IsReadable (M0I s B b) (auxv + BitVec.ofNat 64 (16 * i) + 8#64 + BitVec.ofNat 64 j) ∧
      ¬ (InRange (B + 0x48#64) 8 (auxv + BitVec.ofNat 64 (16 * i) + 8#64 + BitVec.ofNat 64 j) ∨
        stackBelow p.stackLo B (auxv + BitVec.ofNat 64 (16 * i) + 8#64 + BitVec.ofNat 64 j)) :=
    fun b i hi _ j hj => by
      rw [e8, hadd]
      exact ⟨readable_congr (hpv b _) (hrd _ (by omega)),
        fun h => hoff _ (hAin _ (by omega)) (hFo b _ h)⟩
  have hK : ∀ b i, i ≤ pairs.length → (M0I s B b).read64 (auxv + BitVec.ofNat 64 (16 * i)) = K i :=
    fun b i hi => rdM b _ (fun j hj => by rw [hadd]; exact hoff _ (hAin _ (by omega)))
  have hV : ∀ b i, i < pairs.length → K i = 0x19#64 →
      (M0I s B b).read64 (auxv + BitVec.ofNat 64 (16 * i) + 8#64) = V i :=
    fun b i hi _ => rdM b _ (fun j hj => by rw [e8, hadd]; exact hoff _ (hAin _ (by omega)))
  have hnz : ∀ i, i < pairs.length → K i ≠ 0#64 := fun i hi =>
    ofNat_ne0 (hnz0 i hi) (readLe_lt _ _)
  have hKn : K pairs.length = 0#64 := by
    show BitVec.ofNat 64 (readLe (s false).mem (auxv + BitVec.ofNat 64 (16 * pairs.length)) 8) = 0#64
    rw [hz]
  -- AT_RANDOM
  have hR : ∀ i, i < pairs.length → K i = 0x19#64 →
      (V i + 8#64).toNat + 8 ≤ 2 ^ 64 ∧ BufDisjoint (B + 0x48#64, 8) (V i + 8#64, 8) ∧
      ∀ a, InBuf (V i + 8#64, 8) a → ¬ stackBelow p.stackLo B a ∧ ¬ InRange (B + 0x48#64) 8 a ∧
        (∀ b, IsReadable (M0I s B b) a) ∧ (M0I s B false).read8 a = (M0I s B true).read8 a :=
    fun i hi h25 => by
      have k25 : readLe (s false).mem (auxv + BitVec.ofNat 64 (16 * i)) 8 = 25 :=
        ofNat_inj25 (readLe_lt _ _) h25
      have hp1 : (pairs[i]'hi).1 = 25 := by rw [← (hpr i hi).1]; exact k25
      have hmem : (25, (pairs[i]'hi).2) ∈ pairs := by
        rw [← hp1]; exact List.getElem_mem hi
      obtain ⟨hr16, hrr⟩ := hrnd _ hmem
      have hVi : V i = BitVec.ofNat 64 (pairs[i]'hi).2 := by
        show BitVec.ofNat 64 (readLe (s false).mem (auxv + BitVec.ofNat 64 (16 * i) + 8#64) 8) = _
        rw [e8, (hpr i hi).2.1]
      have hV8 : (V i + 8#64).toNat = (pairs[i]'hi).2 + 8 := by
        rw [hVi, toNat_add_ofNat_q837l _ 8 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnoth : ∀ a, InRange (BitVec.ofNat 64 (pairs[i]'hi).2) 16 a → ¬ env.others a :=
        (hEnv.1.2 auxv i (pairs[i]'hi).2 hA8 (fun i' hi' => hnz0 i' (by omega))).2 k25
          (by rw [← (hpr i hi).2.1, ← e8])
      have hin : ∀ a, InBuf (V i + 8#64, 8) a → InRange (BitVec.ofNat 64 (pairs[i]'hi).2) 16 a :=
        fun a ha => by
          unfold InBuf InRange at ha; dsimp only at ha; rw [hV8] at ha
          unfold InRange; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨by omega, fun a h1 h2 => hnoth a (hin a h2) (hFo false a (Or.inl h1)),
        fun a ha => ⟨fun h => hnoth a (hin a ha) (hFo false a (Or.inr h)),
          fun h => hnoth a (hin a ha) (hFo false a (Or.inl h)), fun b => ?_, ?_⟩⟩
      · have hra := hin a ha
        unfold InRange at hra
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hra
        have e : BitVec.ofNat 64 ((pairs[i]'hi).2 + (a.toNat - (pairs[i]'hi).2)) = a := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have := hrr (a.toNat - (pairs[i]'hi).2) (by omega)
        rw [e] at this
        exact readable_congr (hpv b a) this
      · rw [hbyte false a (hnoth a (hin a ha)), hbyte true a (hnoth a (hin a ha))]
  -- `initPro`
  have hax : ∀ b, U64At (M0I s B b) 0x1010f80#64 auxv := fun b => by
    have hrw : Q772.RwN (M0I s B b) 0x1010f80#64 8 := fun j hj =>
      (W0 b).isRw_q837l ((c.eok b).2.1 _ (libc8_wi j hj))
    have e : (M0I s B b).read64 0x1010f80#64 = auxv := by
      rw [rdM b _ (fun j hj ho => env.others_offImage _ ho (libc8_img j hj))]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, show (0x1010f80#64 : BitVec 64) = libcAddr + 8#64 from rfl, hA8,
        Nat.mod_eq_of_lt auxv.isLt]
    have := u64_rd _ _ hrw
    rw [e] at this; exact this
  refine initPro (E := s) hT hlt hB16
    (fun b o ho => by rw [← hB]; exact fM_rwN_q837l c b o ho) (fun _ => auxv) hax (fun T0 hT0 => ?_)
  -- the loop
  have hLI0 : LI T0 B p.stackLo auxv (M0I s B) (fun b => iV (fR (s b) B 0#64) B auxv)
      (fun b => (s b).os) (fun b j => ((s b).vregs.read j).extractLsb' 0 64) (¬ p.sec.regs 31) 0 := by
    refine ⟨fun b => (hT0 b).pc, fun b => (hT0 b).sp, fun b => (hT0 b).status, fun b => (hT0 b).dit,
      fun b => ?_, fun b => by rw [(hT0 b).regs]; simp [iV],
      fun b => by rw [(hT0 b).regs]; simp [iV], fun b j _ _ => (hT0 b).regs j,
      fun b a => by rw [(hT0 b).mem]; exact ⟨rfl, rfl⟩, fun b a _ => by rw [(hT0 b).mem],
      fun j hj => ?_, fun b => (hT0 b).os, fun b => by rw [(hT0 b).tp]; exact (c.eok b).1,
      by rw [(hT0 false).fpsr, (hT0 true).fpsr]; exact c.low.2.2.2.2.2.2.2.2.2.2.1,
      by rw [(hT0 false).excl, (hT0 true).excl]; exact c.low.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun b j _ _ => by rw [(hT0 b).vregs],
      fun e => by rw [(hT0 false).regs, (hT0 true).regs]; simp [iV, fR, upd]; exact c.low.1 31 e⟩
    · have hw : Q772.Wrote (Win (s false).sp 0x50) (s b).mem (T0 b).mem := by
        rw [(hT0 b).mem]; exact W0 b
      exact iLo (c.ld b) hw
        (fun x hx hg => env.others_offImage x (hWo b x hx) (Q812W2.img_frozen (Or.inl hg)))
        (fun x hx => c.winRw b hx)
    · rw [(hT0 false).mem, (hT0 true).mem]
      have u : ∀ b, U64At (M0I s B b) (B + 0x48#64) (iSeed B) := fun b =>
        u64_w64_q837l ((W2 b).rwN (r b 0x48 (by omega)))
      have j8 : j < (leBytes64 (iSeed B)).length := by rw [len_leBytes64_q837l]; exact hj
      rw [(u false j j8).2, (u true j j8).2]
  refine loopRun hk pairs.length K V hlt hB16 (fun b => by simp [iV, fR]) (fun b => by simp [iV, fR])
    (fun b => by simp [iV, fR])
    (fun a => (hpv false a).1.trans (hpv true a).1.symm)
    (fun a => (hpv false a).2.trans (hpv true a).2.symm) c.os_q837l
    (fun b => ⟨rfl, fun a ha => (W0 b).isRw_q837l ((c.eok b).2.1 a ha), fun a ha => by
      show (M0I s B b).read8 a = 0#8
      rw [(W0 b).rd a (fun w => env.others_offImage a (hWo b a w) (Q812CF4.vmlock_img ha))]
      exact (c.eok b).2.2 a ha⟩)
    (fun a ha h => hFi a h (Q812CF4.vmlock_img ha)) hax
    (fun j hj h => hFi _ h (libc8_img j hj))
    hK hKr hnz hV hVr hR (by rw [hD48]; omega)
    (fun b a ha => (W0 b).isRw_q837l (c.winRw b (by
      unfold InBuf InRange at ha; dsimp only at ha; rw [hD48] at ha
      unfold Win; omega)))
    (fun a ha => ⟨fun hf => hFi a (Or.inl ha) (Q812W2.img_frozen hf), fun h => by
      unfold InBuf InRange at ha; dsimp only at ha; rw [hD48] at ha
      unfold stackBelow at h; omega⟩)
    ⟨by omega, by omega, fun b a ha => ⟨(W0 b).isRw_q837l ((c.stk_q837l b).2.2 a (by
      rw [hsp b]; unfold stackBelow at ha ⊢; omega)).1, hFi a (Or.inr ha)⟩⟩
    (fun Tn hLI => ?_) pairs.length 0 T0 (by omega) hLI0
  -- the terminating key
  have hKTn : ∀ b, (Tn b).mem.read64 (auxv + BitVec.ofNat 64 (16 * pairs.length)) = 0#64 := fun b => by
    rw [rd64_congr (fun j hj => hLI.rd b _ (hKr b _ (Nat.le_refl _) j hj).2), hK b _ (Nat.le_refl _), hKn]
  have hKTr : ∀ b, (Tn b).mem.canRead (auxv + BitVec.ofNat 64 (16 * pairs.length)) 8 = true := fun b =>
    Q812C.canRead_of 8 _ (fun j hj => readable_congr (hLI.pv b _) (hKr b _ (Nat.le_refl _) j hj).1)
  refine keyStep (E := Tn) (fun b => hLI.sv b) hlt auxv (BitVec.ofNat 64 (16 * pairs.length)) 0#64
    (fun b => hLI.r0 b) (fun b => hLI.r19 b) hKTr hKTn (fun _ T1 hT1 => ?_)
    (fun h => absurd h (by decide)) (fun h => absurd rfl h)
  have hrwT : ∀ b a, IsRw (M0I s B b) a → IsRw (Tn b).mem a := fun b a h =>
    Q772.isRw_congr_q837l (hLI.pv b a) h
  refine initExit (E := Tn) hT1 hlt hB16
    (fun b => by
      show (Tn b).regs.read 20#5 = _
      rw [hLI.rhi b 20#5 (by decide) (by decide)]; simp [iV, fR])
    (fun b o ho j hj => hrwT b _ ((W0 b).isRw_q837l (by
      have := r b o ho j hj; exact this)))
    (fun b j hj => hrwT b _ ((W0 b).isRw_q837l (by
      have := ctx_rw_q837l (c.mb_q837l b).1.1 (ctx_hs (o := 0) (i := j) (by omega))
      rw [show mallocCtxAddr + BitVec.ofNat 64 0 + BitVec.ofNat 64 j = mallocCtxAddr + BitVec.ofNat 64 j by
        rw [add_ofNat_add_q837l, Nat.zero_add]] at this
      exact this)))
    (fun b j hj => hrwT b _ ((W0 b).isRw_q837l (by
      have := ctx_rw_q837l (c.mb_q837l b).1.1 (ctx_hs (o := 8) (i := j) (by omega))
      exact this)))
    (fun Tf hTf => Hpost auxv pairs.length Tn Tf ?_ hTf)
  exact hLI

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZV
/-!
# q812 `__malloc_alloc_meta` (Brief R): after the initialization, to the slow path

`bb48Run`: `0x100bb48` with the free ring empty (`ctx+0x10 = 0`) and no `meta` ready
(`ctx+0x20 = 0`) to `0x100bc10` (`add x1`, `ldr x19`, `cbz`, `ldr x0`, `cbz`), generic in the
memory and the registers (the state `initRun` leaves has `x30` and `x0`–`x18` from `memcpy`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (sLd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {s E : Bool → State}

theorem bb48Run {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) 0x100bb48#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (h20 : ∀ b, v b 20#5 = 0x1011000#64)
    (hC : ∀ b, U64At (m b) (mallocCtxAddr + 0x10#64) 0#64)
    (hN : ∀ b, U64At (m b) (mallocCtxAddr + 0x20#64) 0#64)
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100bc10#64 B (m b)
      (upd (upd (upd (v b) 1#5 0x1011218#64) 19#5 0#64) 0#5 0#64) (ps b) (O b)) → TR k s T Q) :
    TR k s S Q := by
  refine stR_q837l hS hlt 0xab48 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false)
    0x100bb4c#64 1 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc]; simp [h20 b]) (fun T hT => ?_)
  refine sLd hT hlt 0xab4c .W64 .X64 19 (.Offset (.gpr 1#5) 0x10#64) (mallocCtxAddr + 0x10#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hT b).regs, mallocCtxAddr])
    (fun b => (Q812C.u64_read (hC b)).2) (fun b => by simp [(Q812C.u64_read (hC b)).1])
    (fun T hT' => ?_)
  clear hT
  refine stJ_q837l hT' hlt 0xab50 (.cbz .W64 false (.gpr 19#5) 0x238#64) 0x100bd88#64 rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc]) (fun T hT => ?_)
  clear hT'
  refine sLd hT hlt 0xad88 .W64 .X64 0 (.Offset (.gpr 1#5) 0x20#64) (mallocCtxAddr + 0x20#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hT b).regs, mallocCtxAddr])
    (fun b => (Q812C.u64_read (hN b)).2) (fun b => by simp [(Q812C.u64_read (hN b)).1])
    (fun T hT' => ?_)
  clear hT
  refine stJ_q837l hT' hlt 0xad8c (.cbz .W64 false (.gpr 0#5) 0xfffffffffffffe84#64) 0x100bc10#64 rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc]) (fun T hT => ?_)
  exact H T hT

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZW
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path with `x30` generic

`fRX`, `SlowKX`: `SlowK` with `x30` any value (after the initialization it is `memcpy`'s
leftover). `slowRX`: `slowR` (copied) for `fRX`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {X : Bool → BitVec 64}

theorem slowRX {k : State → State} (hk : KernelOk k) (c : AC env p s) (hinit : p.st.initDone = 1)
    (hring : p.st.freeMetaRing = []) (hc0 : p.st.availMetaCount = 0)
    (hav : 0 < p.st.availMetaAreas) {T : Bool → State}
    (hT : ∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os) :
    TR k s T (QA env p s) := by
  have hsi := c.si_q837l
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  obtain ⟨pAl, pLo, pHi⟩ := i9 hav
  unfold PURE_MMAP_MIN_ADDR at pLo; unfold PURE_USER_VA_LIMIT at pHi
  have h80 := c.sp80_q837l
  have hstk := (c.stk_q837l false).1
  have hsp48 := (c.stk_q837l false).2.1
  unfold allocMetaStack at hstk
  have hBn : (fB (s false).sp).toNat = (s false).sp.toNat - 0x50 := fB_nat_q837l h80
  have hmb := c.mb_q837l
  have hsep := (hmb false).2.1
  have habs := (hmb false).2.2.1
  -- windows
  have w30 : ∀ a, Win (fB (s false).sp) 0x30 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; rw [hBn] at h; omega
  have w50 : ∀ a, InRange (fB (s false).sp) 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold InRange at h; unfold Win; rw [hBn] at h; omega
  have w50' : ∀ a, Win (s false).sp 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; omega
  have winRw : ∀ b a, Win (s false).sp 336 a → IsRw (s b).mem a := fun b a h => (c.w336Rw_q837l b h).1
  have winNI : ∀ a, Win (s false).sp 336 a → ¬ InImage a := fun a h => (c.w336Rw_q837l false h).2
  -- the page
  have hpn0 : ∀ b i, i < 4096 →
      (s b).mem.perm (p.st.availMetaAreaBrk + BitVec.ofNat 64 i) = some Perm.protNone :=
    fun b i hi => (hmb b).1.2.2.2.2.1 i (by omega)
  have pPerm : ∀ b x, InRange p.st.availMetaAreaBrk 4096 x → (s b).mem.perm x = some Perm.protNone :=
    fun b x h => by
      obtain ⟨e, hl⟩ := inRange_off h
      rw [e]; exact hpn0 b _ hl
  have notP : ∀ b x, IsRw (s b).mem x → ¬ InRange p.st.availMetaAreaBrk 4096 x := fun b x hr h => by
    have := hr.1; rw [pPerm b x h] at this; cases this
  obtain ⟨r, hrl, hr1, hr2⟩ := (hmb false).2.2.2.2.2.2.2.1 hav
  have pRes : ∀ x, InRange p.st.availMetaAreaBrk 4096 x → InReserve p.rs x := fun x h =>
    ⟨r, List.mem_of_getLast? hrl, by unfold InRange at h ⊢; omega⟩
  have pReg : ∀ x, InRange p.st.availMetaAreaBrk 4096 x → InMRegion p.st p.rs x := fun x h =>
    Or.inr (Or.inr (Or.inl (pRes x h)))
  have hms : metaShort p.st 1 = true := by simp [metaShort, hring, hc0]
  have hW0 : BitVec.ofNat 64 p.st.availMetaAreas ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this; omega
  have pgI : ∀ i, i < 8 → InImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have pgW : ∀ i, i < 8 → InWritableImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InWritableImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; right; simp; omega
  have hctx := fun b => (hmb b).1.1
  obtain ⟨VV, hVV⟩ : ∃ VV : Bool → BitVec 5 → BitVec 64, VV = fun b =>
      upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount) := ⟨_, rfl⟩
  have hT2 : ∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (VV b) none (s b).os := by subst hVV; exact hT
  have hBo : (fB (s false).sp).toNat + 0x50 < 2 ^ 64 := by rw [hBn]; omega
  refine rRun (B := fB (s false).sp) (P := p.st.availMetaAreaBrk)
    (W := BitVec.ofNat 64 p.st.availMetaAreas) hk hT2 (fun b => c.hlt_q837l b) c.hal_q837l
    (by rw [hBn]; omega) (by rw [hBn]; omega) (fun b o ho => fM_rwN_q837l c b o ho)
    (fun b a ha => (fM_wrote_q837l c b).isRw_q837l (winRw b a (w30 a ha)))
    (fun y hy => winNI y (hy.elim (w30 y) (w50 y)))
    (fun b => by subst hVV; simp [upd])
    (fun b => keepF64i_q837l c b pgI (pg_bytes_q837l ((hmb b).2.2.2.2.2.2.2.2.2.2.2.2)
      (fun i hi => (c.eok b).2.1 _ (pgW i hi))))
    (fun b => ctxF_q837l c b (c0 := 0x28) (by omega) (hctx b).2.2.2.2.2.2.1) hW0
    (fun b => ctxF_q837l c b (c0 := 0x48) (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.1) pAl (by omega)
    (fun b i hi => by rw [(fM_wrote_q837l c b).perm]; exact hpn0 b i hi)
    (fun b => by have := (c.short_q837l b hms).1; unfold CpuState.physMemAvail at this; omega)
    (fun a ha => notP false a (winRw false a (w30 a ha)))
    (fun T' Mt v' Wt h20 h21 hhi hT' => ?_)
  -- the memory at `0x100bdcc`
  have W336 : ∀ b, Q772.Wrote (Win (s false).sp 336) (s b).mem
      (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)) := fun b =>
    ((fM_wrote_q837l c b).mono_q837l w50').trans_q837l ((rM1_wrote_q837l hBo (fun o ho => fM_rwN_q837l c b o ho)).mono_q837l w50)
  have RD : ∀ b x, ¬ Win (s false).sp 336 x → (Mt b).read8 x = (s b).mem.read8 x := fun b x hx => by
    rw [(Wt b).rd x (fun h => hx (w30 x h)), spnf_rd_q837l, (W336 b).rd x hx]
  have VM : ∀ b x, (Mt b).vmMeta x = (s b).mem.vmMeta x := fun b x => by
    rw [(Wt b).vm, spnf_vm_q837l, (W336 b).vm]
  have PMo : ∀ b x, ¬ InRange p.st.availMetaAreaBrk 4096 x → (Mt b).perm x = (s b).mem.perm x :=
    fun b x hx => by
      rw [(Wt b).perm, spnf_perm_q837l, (W336 b).perm, if_neg]
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, -⟩, -⟩ := h
      apply hx; unfold InRange; rw [BitVec.toNat_sub] at h1; have := x.isLt; omega
  have PMi : ∀ b x, InRange p.st.availMetaAreaBrk 4096 x → (Mt b).perm x = some Perm.rw :=
    fun b x hx => by
      rw [(Wt b).perm, spnf_perm_q837l, (W336 b).perm, pPerm b x hx, if_pos]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, rfl⟩, rfl⟩
      unfold InRange at hx; rw [BitVec.toNat_sub]; have := x.isLt; omega
  have rwT : ∀ b y, IsRw (s b).mem y → IsRw (Mt b) y := fun b y h =>
    Q772.isRw_congr_q837l ⟨PMo b y (notP b y h), VM b y⟩ h
  have ctxImg : ∀ j, j < 0x3a0 → InImage (mallocCtxAddr + BitVec.ofNat 64 j) := fun j hj => by
    unfold InImage InRange mallocCtxAddr
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have ctxT : ∀ b (c0 : Nat), c0 + 8 ≤ 0x3a0 → ∀ {w : BitVec 64},
      U64At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 c0) w →
      U64At (Mt b) (mallocCtxAddr + BitVec.ofNat 64 c0) w := fun b c0 hc w h =>
    bytes_tr (fun x hx => PMo b x (notP b x hx)) (VM b)
      (fun i hi => RD b _ (fun hw => winNI _ hw (by
        rw [add_ofNat_add_q837l]; exact ctxImg _ (by rw [len_leBytes64_q837l] at hi; omega)))) h
  have ctxT32 : ∀ b (c0 : Nat), c0 + 4 ≤ 0x3a0 → ∀ {w : BitVec 32},
      U32At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 c0) w →
      U32At (Mt b) (mallocCtxAddr + BitVec.ofNat 64 c0) w := fun b c0 hc w h =>
    bytes_tr (fun x hx => PMo b x (notP b x hx)) (VM b)
      (fun i hi => RD b _ (fun hw => winNI _ hw (by
        rw [add_ofNat_add_q837l]; exact ctxImg _ (by rw [len_leBytes32_q837l] at hi; omega)))) h
  have ctx0T : ∀ b {w : BitVec 64}, U64At (s b).mem mallocCtxAddr w → U64At (Mt b) mallocCtxAddr w :=
    fun b w h => bytes_tr (fun x hx => PMo b x (notP b x hx)) (VM b)
      (fun i hi => RD b _ (fun hw => winNI _ hw (ctxImg _ (by rw [len_leBytes64_q837l] at hi; omega)))) h
  -- the frame
  have rdR : ∀ b x, ¬ Win (fB (s false).sp) 0x30 x →
      (Mt b).read8 x = (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)).read8 x :=
    fun b x h => by rw [(Wt b).rd x h, spnf_rd_q837l]
  have nwF : ∀ o, o + 8 ≤ 0x50 → ∀ i, i < 8 →
      ¬ Win (fB (s false).sp) 0x30 (fB (s false).sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi h => by
      unfold Win at h; rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)] at h; omega
  have r64 : ∀ b o, o + 8 ≤ 0x50 →
      (Mt b).read64 (fB (s false).sp + BitVec.ofNat 64 o) =
        (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)).read64
          (fB (s false).sp + BitVec.ofNat 64 o) := fun b o ho =>
    Q772.read64_congr_q837l (P := fun y => ¬ Win (fB (s false).sp) 0x30 y) (rdR b) _ (nwF o ho)
  have r640 : ∀ b, (Mt b).read64 (fB (s false).sp) =
      (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)).read64 (fB (s false).sp) :=
    fun b => Q772.read64_congr_q837l (P := fun y => ¬ Win (fB (s false).sp) 0x30 y) (rdR b) _
      (fun i hi h => by
        unfold Win at h; rw [toNat_add_ofNat_q837l _ _ (by omega)] at h; omega)
  have e18 : fB (s false).sp + 0x10#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  have e28 : fB (s false).sp + 0x20#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x28 := by
    rw [BitVec.add_assoc]; rfl
  have e38 : fB (s false).sp + 0x30#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x38 := by
    rw [BitVec.add_assoc]; rfl
  have RR := fun b => rM1_rd_q837l (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)
  have FR := fun b => fM_rd_q837l (s b) (fB (s false).sp)
  have vv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → VV b j = (s b).regs.read j :=
    fun b j h1 h2 h3 => by
      subst hVV
      show upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5 _ j = _
      rw [uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1]
      exact fRX_hi_q837l _ _ _ _ j h1 h2 h3
  -- the flight slots and the live blocks are off the page
  have hfl := (hmb false).2.2.2.2.2.2.2.2.2.2.1
  have shl : ∀ (hn : 0 < p.st.availMetaAreas), p.st.availMetaAreas - 1 + 1 = p.st.availMetaAreas :=
    fun hn => by omega
  have newOld : ∀ x, InMRegion (npSt p.st (rArgs p.st)) p.rs x → InMRegion p.st p.rs x := by
    intro x hx
    rcases hx with h | h | h | h
    · exact Or.inl h
    · rcases np_inMetaArea_q837l.mp h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact pReg x h'
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  refine slowTail_q837l c hring hc0 hinit (a := rArgs p.st) (rs' := p.rs)
    (NR := InRange p.st.availMetaAreaBrk 4096) (Mt := Mt) (O := fun b => mpOs (s b).os)
    { fr29 := fun b => by rw [r640, (RR b).2.2.2.2.1, (FR b).1]
      fr30 := fun b => by rw [r64 b 8 (by omega), (RR b).2.2.2.2.2.1, (FR b).2.1]
      fr19 := fun b => by rw [r64 b 0x10 (by omega), (RR b).2.2.2.2.2.2.1, (FR b).2.2.1]
      fr20 := fun b => by
        rw [e18, r64 b 0x18 (by omega), ← e18, (RR b).2.2.2.2.2.2.2, (FR b).2.2.2]
      fr21 := fun b => by
        rw [r64 b 0x20 (by omega), (RR b).1]
        exact vv b 21#5 (by decide) (by decide) (by decide)
      fr22 := fun b => by
        rw [e28, r64 b 0x28 (by omega), ← e28, (RR b).2.1]
        exact vv b 22#5 (by decide) (by decide) (by decide)
      fr23 := fun b => by
        rw [r64 b 0x30 (by omega), (RR b).2.2.1]
        exact vv b 23#5 (by decide) (by decide) (by decide)
      fr24 := fun b => by
        rw [e38, r64 b 0x38 (by omega), ← e38, (RR b).2.2.2.1]
        exact vv b 24#5 (by decide) (by decide) (by decide)
      fw := fun b o ho i hi => rwT b _ (winRw b _ (w50' _ (win50_set_q837l h80 o ho i hi)))
      u0 := fun b => ctx0T b (hctx b).1
      u8 := fun b => ctxT32 b 0x08 (by omega) (hctx b).2.1
      uc := fun b => ctxT32 b 0x0c (by omega) (hctx b).2.2.1
      u10 := fun b => by
        have := ctxT b 0x10 (by omega) (hctx b).2.2.2.1
        rw [hring] at this; exact this
      u28 := fun b => by
        show U64At _ _ (BitVec.ofNat 64 (p.st.availMetaAreas - 1 + 1))
        rw [shl hav]; exact ctxT b 0x28 (by omega) (hctx b).2.2.2.2.2.2.1
      u30 := fun b => ctxT b 0x30 (by omega) (hctx b).2.2.2.2.2.2.2.1
      u38 := fun b => ctxT b 0x38 (by omega) (hctx b).2.2.2.2.2.2.2.2.1
      u40 := fun b => ctxT b 0x40 (by omega) (hctx b).2.2.2.2.2.2.2.2.2.1
      u398 := fun b => ctxT b 0x398 (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      avb := rfl
      cnt := by show p.st.availMetaAreas - 1 + 1 < 2 ^ 64; omega
      prw := fun b i hi => isRw_of_lazy_q837l (PMi b _ (inRange_add_q837l (by omega) hi))
        (by rw [lazy_congr (VM b _)]; exact c.anl b i (by omega))
      pnr := fun i hi => inRange_add_q837l (by omega) hi
      pv := fun b x hx => ⟨PMo b x hx, VM b x⟩
      rd := fun b x hx => RD b x (fun h => hx (Or.inl h))
      nreg := fun x hx => Or.inr (Or.inl (np_inMetaArea_q837l.mpr (Or.inr hx)))
      nfp := fun b x hx => Or.inr ⟨pReg x hx,
        fun hl => (hsep.2.2.1 x (live_top c.si_q837l habs hl)).1 (pRes x hx),
        fun ⟨m, hm, hr⟩ => notP b x (meta_rw (hmb b).1.2.1
          (slot_meta c.si_q837l (SlotOf.at c.si_q837l (hfl.2 m hm).1) hr)) hx⟩
      nfz := fun b x hx => Or.inr (pPerm b x hx)
      pAl := pAl
      pLo := pLo
      pHi := by show p.st.availMetaAreaBrk.toNat + 4096 ≤ 2 ^ 48; omega
      pe := fun x => by
        by_cases h : InRange p.st.availMetaAreaBrk 4096 x
        · rw [PMi false x h, PMi true x h]
        · rw [PMo false x h, PMo true x h]; exact c.low.2.2.2.2.1 x
      ve := fun x => by rw [VM, VM]; exact c.low.2.2.2.2.2.1 x
      ml := fun a ha => by
        by_cases hw : Win (s false).sp 336 a
        · exact absurd (Or.inr (c.win336_q837l false hw)) ha
        · rw [RD false a hw, RD true a hw]; exact c.low.2.2.2.2.2.2.1 a (fun h => ha (Or.inl h))
      os := by
        obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := c.os_q837l
        exact ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, by simp only [mpOs]; rw [o11]⟩
      osf := fun b => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ph := fun b => by
        have := (c.short_q837l b hms).1; unfold CpuState.physMemAvail at this
        show (s b).os.physMemAvail - 4096 + 4096 = _; omega
      brk := fun b => (hmb b).1.2.2.2.2.2.1
      gr := fun x hx => by
        rcases hx with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (np_inMetaArea_q837l.mpr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      new := fun b x hx => Or.inl (newOld x hx)
      mg := fun b => ⟨[], by simp, by simp, fun x hx => Or.inl (by
        by_cases h : InRange p.st.availMetaAreaBrk 4096 x
        · rw [pPerm b x h]; rfl
        · rwa [PMo b x h] at hx)⟩
      lz := fun b i hi => by
        have hi' : i < 4096 * (p.st.availMetaAreas - 1) := hi
        show (Mt b).isLazyFree (p.st.availMetaAreaBrk + 4096#64 + BitVec.ofNat 64 i) = false
        rw [lazy_congr (VM b _), add_ofNat_add_q837l]; exact c.anl b (4096 + i) (by omega)
      sep := ⟨fun x hx => hsep.1 x (newOld x hx), hsep.2.1, hsep.2.2.1, hsep.2.2.2.1,
        hsep.2.2.2.2.1,
        fun x hx => (np_inMetaArea_q837l.mp hx).elim (hsep.2.2.2.2.2.1 x) (fun h => Or.inl (pRes x h)),
        hsep.2.2.2.2.2.2.1, hsep.2.2.2.2.2.2.2⟩
      air := fun h => ⟨r, hrl, by
        show r.1.toNat + 4096 ≤ (p.st.availMetaAreaBrk + 4096#64).toNat ∧
          (p.st.availMetaAreaBrk + 4096#64).toNat + 4096 * (p.st.availMetaAreas - 1) ≤
            r.1.toNat + 4096 * r.2
        rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega⟩
      rmap := fun b x hx => by
        by_cases h : InRange p.st.availMetaAreaBrk 4096 x
        · rw [PMi b x h]; rfl
        · rw [PMo b x h]; exact (hmb b).2.2.2.2.2.2.2.2.1 x hx
      pnone := fun b i hi => by
        have hi' : i < 4096 * (p.st.availMetaAreas - 1) := hi
        show (Mt b).perm (p.st.availMetaAreaBrk + 4096#64 + BitVec.ofNat 64 i) = _
        rw [add_ofNat_add_q837l, PMo b _ (by
          unfold InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega)]
        exact (hmb b).1.2.2.2.2.1 (4096 + i) (by omega)
      si1 := fun h => by
        show (p.st.availMetaAreaBrk + 4096#64).toNat % 4096 = 0 ∧
          65536 ≤ (p.st.availMetaAreaBrk + 4096#64).toNat ∧
          (p.st.availMetaAreaBrk + 4096#64).toNat + 4096 * (p.st.availMetaAreas - 1) ≤ 2 ^ 48
        rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega
      si2 := i11
      si3 := by show p.st.brkCur.toNat ≤ _; omega
      si4 := fun h => by have := (i13 h).2.1; omega
      si5 := fun h => i14 ⟨fun h' => by have := (i13 h').2.1; omega, h⟩
      si6 := fun h => by
        have := i28.1 h
        show 2 ^ (p.st.metaAllocShift + 1) - 2 - 2 * p.st.metaAllocShift ≤
          (p.st.metaAreas.filter MetaAreaDesc.fromMmap).length + (if true = true then 1 else 0) +
            (p.st.availMetaAreas - 1)
        simp only [if_true]; omega }
    hT' (fun b => (h20 b).trans (by subst hVV; simp [upd, fR, fRX])) h21
    (fun b j h25 h29 h30 => (hhi b j h25 h30).trans (vv b j (by omega) h29 h30))

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZZ
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path with `x30` generic

`slowB2X`: `slowB2` (copied) for `fRX`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {X : Bool → BitVec 64}

theorem slowB2X {k : State → State} (hk : KernelOk k) (c : AC env p s) (hinit : p.st.initDone = 1)
    (hring : p.st.freeMetaRing = []) (hc0 : p.st.availMetaCount = 0)
    (hav : p.st.availMetaAreas = 0) (hcb0 : p.st.ctxBrk ≠ 0#64) (hcbm : p.st.ctxBrk ≠ -1#64)
    {T : Bool → State}
    (hT : ∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os)
    (HOK : p.st.ctxBrk.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT →
      (rM1 (fM (s false) (fB (s false).sp)) (VV0X s X p.st.availMetaCount false) (fB (s false).sp)).canMap
        p.st.ctxBrk (4096 + BRK_GUARD_GAP) = true →
      ∀ (v1 : Bool → BitVec 5 → BitVec 64) (T : Bool → State),
      (∀ b, v1 b 1#5 = 0x1011218#64) → (∀ b, v1 b 24#5 = 4096#64) →
      (∀ b (j : BitVec 5), 19 ≤ j.toNat → j ≠ 24#5 → v1 b j = VV0X s X p.st.availMetaCount b j) →
      (∀ b, SV (s b) (T b) 0x100bd28#64 (fB (s false).sp)
        ((rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)).mapZero
          p.st.ctxBrk 4096)
        (b2V (v1 b) p.st.ctxBrk) (some (fsub64 (p.st.ctxBrk + 4096#64) (p.st.ctxBrk + 4096#64)))
        (brkOs (s b).os p.st.ctxBrk)) →
      TR k s T (QA env p s)) :
    TR k s T (QA env p s) := by
  have hsi := c.si_q837l
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  have h80 := c.sp80_q837l
  have hstk := (c.stk_q837l false).1
  have hsp48 := (c.stk_q837l false).2.1
  unfold allocMetaStack at hstk
  have hBn : (fB (s false).sp).toNat = (s false).sp.toNat - 0x50 := fB_nat_q837l h80
  have hmb := c.mb_q837l
  have w50 : ∀ a, InRange (fB (s false).sp) 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold InRange at h; unfold Win; rw [hBn] at h; omega
  have w50' : ∀ a, Win (s false).sp 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; omega
  have winNI : ∀ a, Win (s false).sp 336 a → ¬ InImage a := fun a h => (c.w336Rw_q837l false h).2
  have hms : metaShort p.st 1 = true := by simp [metaShort, hring, hc0]
  have hctx := fun b => (hmb b).1.1
  have hVV : VV0X s X p.st.availMetaCount = fun b =>
      upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount) := rfl
  have hBo : (fB (s false).sp).toNat + 0x50 < 2 ^ 64 := by rw [hBn]; omega
  have hfi : ∀ y, InRange (fB (s false).sp) 0x50 y → ¬ InImage y := fun y hy => winNI y (w50 y hy)
  have pgI : ∀ i, i < 8 → InImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have pgW : ∀ i, i < 8 → InWritableImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InWritableImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; right; simp; omega
  have ctxI : ∀ c0, c0 + 8 ≤ 0x3a0 → ∀ i, i < 8 →
      InImage (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := fun c0 hc i hi =>
    ctx_image_q837l (ctx_word_q837l c0 i (by omega))
  have hpgF : ∀ b, U64At (fM (s b) (fB (s false).sp)) 0x1010fa8#64 4096#64 := fun b =>
    keepF64i_q837l c b pgI (pg_bytes_q837l ((hmb b).2.2.2.2.2.2.2.2.2.2.2.2)
      (fun i hi => (c.eok b).2.1 _ (pgW i hi)))
  have u28F : ∀ b, U64At (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x28#64) 0#64 := fun b => by
    have := ctxF_q837l c b (c0 := 0x28) (by omega) (hctx b).2.2.2.2.2.2.1
    rwa [hav] at this
  have rM : ∀ b (x y : BitVec 64), (∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) →
      U64At (fM (s b) (fB (s false).sp)) x y →
      U64At (rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)) x y :=
    fun b x y hx h => rM1_u64_q837l (by omega) (fun o ho => fM_rwN_q837l c b o ho) hfi hx h
  have W0 : ∀ b, Q772.Wrote (Win (s false).sp 336) (s b).mem
      (rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)) := fun b =>
    ((fM_wrote_q837l c b).mono_q837l w50').trans_q837l ((rM1_wrote_q837l hBo (fun o ho => fM_rwN_q837l c b o ho)).mono_q837l w50)
  -- the break
  have hC := i14 ⟨hcb0, hcbm⟩
  have hbrk := fun b => (hmb b).1.2.2.2.2.2
  have hph : ∀ b, 4096 ≤ (s b).os.physMemAvail := fun b => by
    have := (c.short_q837l b hms).1; unfold CpuState.physMemAvail at this; omega
  -- `0x100bc10` to `0x100bc34`
  refine pRun_q837l (B := fB (s false).sp) hT (fun b => c.hlt_q837l b) c.hal_q837l (by omega)
    (fun b o ho => fM_rwN_q837l c b o ho) hfi (fun b => by simp [upd]) hpgF u28F
    (fun T1 v1 h1' h24' hhi1 hT1 => ?_)
  have h20 : ∀ b, v1 b 20#5 = 0x1011000#64 := fun b => by
    rw [hhi1 b 20#5 (by decide) (by decide)]; simp [upd, fR, fRX]
  refine b2Run (C := p.st.ctxBrk) hk hT1 (fun b => c.hlt_q837l b) h1' h20 h24'
    (fun b => rM b _ _ (ctxI 0x398 (by omega))
      (ctxF_q837l c b (c0 := 0x398) (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
    (fun b => rM b _ _ (ctxI 0x28 (by omega)) (u28F b)) hcb0
    (by rw [show (0xffffffffffffffff#64 : BitVec 64) = -1#64 by decide]; exact hcbm)
    (fun b => (hbrk b).1.trans hC.1.symm)
    (fun b => by rw [(hbrk b).2, hC.1]; exact i11) hC.2 hph
    (fun a => ((W0 false).perm a).trans ((c.low.2.2.2.2.1 a).trans ((W0 true).perm a).symm))
    (fun T2 hT2 => ?_) (fun hG1 hG2 T2 hT2 => HOK hG1 hG2 v1 T2 h1' h24' hhi1 hT2)
  -- a failed `brk`: on through the `mmap` branch
  have q398 : ∀ b, Q772.RwN (rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b)
      (fB (s false).sp)) (mallocCtxAddr + 0x398#64) 8 := fun b =>
    u64_rwN_q837l (rM b _ _ (ctxI 0x398 (by omega))
      (ctxF_q837l c b (c0 := 0x398) (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
  have hne : ∀ (j : BitVec 5), 25 ≤ j.toNat → ∀ d : BitVec 5, d.toNat < 25 → j ≠ d :=
    fun j hj d hd e => by subst e; omega
  refine mTailX_q837l (X := X) hk c hinit hring hc0 hav hVV hT2
    (fun b => ((W0 b).mono_q837l (fun a h => Or.inl h)).trans_q837l
      ((Q772.Wrote.w64_q837l _ r398_set_q837l (q398 b)).mono_q837l (fun a h => Or.inr h)))
    (fun b y hy => (Q772.Wrote.w64_q837l _ r398_set_q837l (q398 b)).rd y
      (fun h => hfi y hy (r398_img_q837l h)))
    (fun b => u64_w64_q837l (q398 b))
    (fun b => by simp [b2V, upd]; exact h20 b)
    (fun b => by simp [b2V, upd]; exact h24' b)
    (fun b j h25 h29 h30 => ?_)
  have e1 : upd (upd (upd (upd (b2V (v1 b) p.st.ctxBrk) 0#5 p.st.ctxBrk) 0#5 0x1011218#64) 2#5
      0xffffffffffffffff#64) 1#5 0#64 j = v1 b j := by
    simp [b2V, upd, hne j h25 0#5 (by decide), hne j h25 1#5 (by decide), hne j h25 2#5 (by decide),
      hne j h25 8#5 (by decide), hne j h25 21#5 (by decide), hne j h25 22#5 (by decide)]
  rw [e1, hhi1 b j (by omega) (hne j h25 24#5 (by decide))]
  show upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5 _ j = _
  rw [uhi_q837l _ _ _ _ (by decide) (by omega), uhi_q837l _ _ _ _ (by decide) (by omega),
    uhi_q837l _ _ _ _ (by decide) (by omega)]
  exact fRX_hi_q837l _ _ _ _ j (by omega) h29 h30

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZZC
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path with `x30` generic

`slowB1X`: `slowB1` (copied) for `fRX`; `slowKX_all`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
section
variable {env : HeapEnv}

set_option maxHeartbeats 4000000 in
theorem slowB1X {k : State → State} (hk : KernelOk k) : ∀ p s, SlowB1X k env p s := by
  intro p s c hinit hring hc0 hav hcb0 X T hT
  have hsi := c.si_q837l
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  have h80 := c.sp80_q837l
  have hstk := (c.stk_q837l false).1
  have hsp48 := (c.stk_q837l false).2.1
  unfold allocMetaStack at hstk
  have hBn : (fB (s false).sp).toNat = (s false).sp.toNat - 0x50 := fB_nat_q837l h80
  have hmb := c.mb_q837l
  have w50 : ∀ a, InRange (fB (s false).sp) 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold InRange at h; unfold Win; rw [hBn] at h; omega
  have w50' : ∀ a, Win (s false).sp 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; omega
  have w60 : ∀ a, Win (fB (s false).sp) 0x60 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; rw [hBn] at h; omega
  have winRw : ∀ b a, Win (s false).sp 336 a → IsRw (s b).mem a := fun b a h => (c.w336Rw_q837l b h).1
  have winNI : ∀ a, Win (s false).sp 336 a → ¬ InImage a := fun a h => (c.w336Rw_q837l false h).2
  have hms : metaShort p.st 1 = true := by simp [metaShort, hring, hc0]
  have hctx := fun b => (hmb b).1.1
  have hVV : VV0X s X p.st.availMetaCount = fun b =>
      upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount) := rfl
  have hBo : (fB (s false).sp).toNat + 0x50 < 2 ^ 64 := by rw [hBn]; omega
  have hfi : ∀ y, InRange (fB (s false).sp) 0x50 y → ¬ InImage y := fun y hy => winNI y (w50 y hy)
  have pgI : ∀ i, i < 8 → InImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have pgW : ∀ i, i < 8 → InWritableImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InWritableImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; right; simp; omega
  have ctxI : ∀ c0, c0 + 8 ≤ 0x3a0 → ∀ i, i < 8 →
      InImage (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := fun c0 hc i hi =>
    ctx_image_q837l (ctx_word_q837l c0 i (by omega))
  have hpgF : ∀ b, U64At (fM (s b) (fB (s false).sp)) 0x1010fa8#64 4096#64 := fun b =>
    keepF64i_q837l c b pgI (pg_bytes_q837l ((hmb b).2.2.2.2.2.2.2.2.2.2.2.2)
      (fun i hi => (c.eok b).2.1 _ (pgW i hi)))
  have u28F : ∀ b, U64At (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x28#64) 0#64 := fun b => by
    have := ctxF_q837l c b (c0 := 0x28) (by omega) (hctx b).2.2.2.2.2.2.1
    rwa [hav] at this
  have rM : ∀ b (x y : BitVec 64), (∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) →
      U64At (fM (s b) (fB (s false).sp)) x y →
      U64At (rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)) x y :=
    fun b x y hx h => rM1_u64_q837l (by omega) (fun o ho => fM_rwN_q837l c b o ho) hfi hx h
  have W0 : ∀ b, Q772.Wrote (Win (s false).sp 336) (s b).mem
      (rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)) := fun b =>
    ((fM_wrote_q837l c b).mono_q837l w50').trans_q837l ((rM1_wrote_q837l hBo (fun o ho => fM_rwN_q837l c b o ho)).mono_q837l w50)
  -- the break
  obtain ⟨hma, hav', hbc⟩ := i13 hcb0
  have hbrk := fun b => (hmb b).1.2.2.2.2.2
  have hph : ∀ b, 8192 ≤ (s b).os.physMemAvail := fun b => by
    have := (c.short_q837l b hms).1; unfold CpuState.physMemAvail at this; omega
  have e3 : PURE_MMAP_MIN_ADDR = 65536 := rfl
  rw [e3] at i10
  have u398F : ∀ b, U64At (rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp))
      (mallocCtxAddr + 0x398#64) 0#64 := fun b => by
    have := rM b _ _ (ctxI 0x398 (by omega))
      (ctxF_q837l c b (c0 := 0x398) (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    rwa [hcb0] at this
  have q398 : ∀ b, Q772.RwN (rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b)
      (fB (s false).sp)) (mallocCtxAddr + 0x398#64) 8 := fun b => u64_rwN_q837l (u398F b)
  have hne : ∀ (j : BitVec 5), 25 ≤ j.toNat → ∀ d : BitVec 5, d.toNat < 25 → j ≠ d :=
    fun j hj d hd e => by subst e; omega
  have vv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 →
      VV0X s X p.st.availMetaCount b j = (s b).regs.read j := fun b j h1 h2 h3 => by
    show upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5 _ j = _
    rw [uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1]
    exact fRX_hi_q837l _ _ _ _ j h1 h2 h3
  -- `0x100bc10` to `0x100bc34`
  refine pRun_q837l (B := fB (s false).sp) hT (fun b => c.hlt_q837l b) c.hal_q837l (by omega)
    (fun b o ho => fM_rwN_q837l c b o ho) hfi (fun b => by simp [upd]) hpgF u28F
    (fun T1 v1 h1' h24' hhi1 hT1 => ?_)
  have h20 : ∀ b, v1 b 20#5 = 0x1011000#64 := fun b => by
    rw [hhi1 b 20#5 (by decide) (by decide)]; simp [upd, fR, fRX]
  refine b1Run (S0 := p.st.brkStart) hk hT1 (fun b => c.hlt_q837l b) h1' h20 h24' u398F
    (fun b => rM b _ _ (ctxI 0x28 (by omega)) (u28F b))
    (fun b => (hbrk b).1.trans hbc) (fun b => (hbrk b).2) i10 hph
    (fun a => ((W0 false).perm a).trans ((c.low.2.2.2.2.1 a).trans ((W0 true).perm a).symm))
    (fun v0 T2 g20 g24 ghi hT2 => ?_) (fun hG v0 T2 gA g30 g20 g21 g22 g24 ghi hT2 => ?_)
  · -- a failed `brk`: on through the `mmap` branch
    have W2 : ∀ b, Q772.Wrote R398 (rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b)
        (fB (s false).sp)) (((rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b)
        (fB (s false).sp)).write64 (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).write64
        (mallocCtxAddr + 0x398#64) 0xffffffffffffffff#64) := fun b =>
      (Q772.Wrote.w64_q837l _ r398_set_q837l (q398 b)).trans_q837l
        (Q772.Wrote.w64_q837l _ r398_set_q837l (Q772.rwN_write64_q837l _ _ (q398 b)))
    refine mTailX_q837l (X := X) hk c hinit hring hc0 hav hVV hT2
      (fun b => ((W0 b).mono_q837l (fun a h => Or.inl h)).trans_q837l ((W2 b).mono_q837l (fun a h => Or.inr h)))
      (fun b y hy => (W2 b).rd y (fun h => hfi y hy (r398_img_q837l h)))
      (fun b => u64_w64_q837l (Q772.rwN_write64_q837l _ _ (q398 b))) g20 g24
      (fun b j h25 h29 h30 => ?_)
    rw [ghi b j h25, hhi1 b j (by omega) (hne j h25 24#5 (by decide))]
    exact vv b j (by omega) h29 h30
  · -- a successful `brk`: the guard page, then the tail
    obtain ⟨g1, g2, g3⟩ := hG
    have e1 : BRK_GUARD_GAP = 1048576 := rfl
    have e2 : USER_VA_LIMIT = 2 ^ 48 := rfl
    rw [e1, e2] at g2
    have hn := alB_nat_q837l p.st.brkStart
    have hal : (alB p.st.brkStart).toNat % 4096 = 0 := by omega
    have hpn0 : ∀ b (i : Nat), i < 8192 → (rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b)
        (fB (s false).sp)).perm (alB p.st.brkStart + BitVec.ofNat 64 i) = none := fun b i hi => by
      have hcm : (rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b)
          (fB (s false).sp)).canMap (alB p.st.brkStart) (8192 + BRK_GUARD_GAP) = true := by
        cases b
        · exact g3
        · show Mem.allPerm _ _ (alB p.st.brkStart) _ = true
          rw [← allPerm_congr_q837l (fun a => ((W0 false).perm a).trans
            ((c.low.2.2.2.2.1 a).trans ((W0 true).perm a).symm))]
          exact g3
      exact canMap_none_q837l hcm (by rw [e1]; omega)
    have W2 : ∀ b, Q772.Wrote R398 (rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b)
        (fB (s false).sp)) ((rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b)
        (fB (s false).sp)).write64 (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)) := fun b =>
      Q772.Wrote.w64_q837l _ r398_set_q837l (q398 b)
    -- bytes mapped at entry keep their cells through the break's `mapZero`
    have keep3 : ∀ b y, IsRw (s b).mem y →
        ((((rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero (alB p.st.brkStart) 8192).cells y =
        ((rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).cells y) ∧
        IsRw ((rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)) y := fun b y h => by
      have hr : IsRw ((rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)) y :=
        Q772.isRw_congr_q837l ⟨((W2 b).perm y).trans ((W0 b).perm y), ((W2 b).vm y).trans ((W0 b).vm y)⟩ h
      exact ⟨mz_mapped (by rw [hr.1]; rfl), hr⟩
    have rw3 : ∀ b y, IsRw (s b).mem y → IsRw ((((rM1 (fM (s b) (fB (s false).sp))
        (VV0X s X p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero (alB p.st.brkStart) 8192)) y :=
      fun b y h => cells_isRw (keep3 b y h).1 (keep3 b y h).2
    -- the window is off the new range
    have hD : ∀ a, Win (fB (s false).sp) 0x60 a → ¬ (a - alB p.st.brkStart).toNat < 4096 := fun a ha h => by
      obtain ⟨i, hi, e⟩ := inR_cases_q837l (sub_inR_q837l (n := 8192) (by omega) (by omega) : InRange (alB p.st.brkStart) 8192 a)
        (by omega)
      have hrw := (W0 false).isRw_q837l (winRw false a (w60 a ha))
      have := hrw.1; rw [e, hpn0 false i hi] at this; cases this
    refine mmapFxRun (av := b1A p.st.brkStart) hk hT2 (fun b => c.hlt_q837l b) c.hal_q837l (by rw [hBn]; omega)
      (fun i hi w => winNI _ (w60 _ w) (Q812CF4.vmlock_img (vmIn (by omega))))
      (by rw [hBn]; omega) (fun b a ha => rw3 b a (winRw b a (w60 a ha)))
      (fun b => rd32z (fun i hi => ?_))
      (fun b i hi => rw3 b _ ((c.eok b).2.1 _ (vmWi (by omega))))
      gA g30 rfl rfl (by simp [b1A, upd] <;> decide) (by simp [b1A, upd] <;> decide) (by simp [b1A, upd] <;> decide)
      hal (by show 65536 ≤ (alB p.st.brkStart).toNat; omega)
      (by show (alB p.st.brkStart).toNat + 4096 ≤ 2 ^ 48; omega)
      (fun b => allPerm_of 4096 _ (fun i hi => ?_)) hD
      (fun T3 U M UW hUo MW hT3 => ?_)
    · have hvi := vmIn (i := i) (by omega)
      have hrw := (c.eok b).2.1 _ (vmWi (i := i) (by omega))
      show ((((rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero (alB p.st.brkStart) 8192)).read8 (vmlockAddr + BitVec.ofNat 64 i) = 0#8
      rw [Mem.read8, (keep3 b _ hrw).1, ← Mem.read8,
        (W2 b).rd _ (fun h => by
          have := r398_toNat_q837l h
          have e : (vmlockAddr + BitVec.ofNat 64 i).toNat = 0x1011e20 + i := by
            rw [toNat_add_ofNat_q837l _ _ (by show 0x1011e20 + i < 2 ^ 64; omega)]; rfl
          omega),
        (W0 b).rd _ (fun w => winNI _ w (Q812CF4.vmlock_img hvi))]
      exact (c.eok b).2.2 _ hvi
    · have hp : ((((rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)).write64
          (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero (alB p.st.brkStart) 8192)).perm
          (alB p.st.brkStart + BitVec.ofNat 64 i) = some Perm.rw := by
        unfold Mem.perm
        rw [mz_cells_in_q837l (by rw [(W2 b).perm]; exact hpn0 b i (by omega))
          (by rw [show alB p.st.brkStart + BitVec.ofNat 64 i - alB p.st.brkStart = BitVec.ofNat 64 i by
            bv_omega]; simp; omega)]
      exact (congrArg (fun o : Option Perm => !o.frozen) hp).trans rfl
    · refine b1OkX_q837l (X := X) hk c hinit hring hc0 hav hcb0 ⟨g1, by rw [e1, e2]; exact g2, g3⟩ (U := fun b => (U b).mem)
        UW MW g20 g21 g22 g24 (fun b j h25 h29 h30 => ?_) hT3
      rw [ghi b j h25 h30, hhi1 b j (by omega) (hne j h25 24#5 (by decide))]
      exact vv b j (by omega) h29 h30

end

theorem slowKX_all {k : State → State} (hk : KernelOk k) {env : HeapEnv} :
    ∀ p s, SlowKX k env p s := by
  intro p s c hinit hring hc0 X T hT
  by_cases hav : 0 < p.st.availMetaAreas
  · exact slowRX hk c hinit hring hc0 hav hT
  have hav0 : p.st.availMetaAreas = 0 := by omega
  by_cases hm : p.st.ctxBrk = -1#64
  · exact slowMX_q837l hk c hinit hring hc0 hav0 hm hT
  by_cases h0 : p.st.ctxBrk = 0#64
  · exact slowB1X hk p s c hinit hring hc0 hav0 h0 X T hT
  exact slowB2X hk c hinit hring hc0 hav0 h0 hm hT
    (fun hG1 hG2 v1 T' h1 h24 hhi hT' =>
      b2OkX_q837l (X := X) hk c hinit hring hc0 hav0 h0 hm hG1 hG2 v1 T' h1 h24 hhi hT')

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZZD
/-!
# q812 `__malloc_alloc_meta` (Brief R): memory facts for the first call's stand-in entry

After the initialization the run is at `0x100bc10` with memory `xM (Tn b).mem B` (`Tn` the state
`LI` describes after the `auxv` walk). The stand-in entry state of `initTail` has exactly this
memory; `fM` of it writes the frame words that are already there (`write64_self`), so the slow
path's memory `fM (s' b) B` is `xM (Tn b).mem B`.

* `write8_self`, `write64_self`: writing the bytes already there to read-write memory;
* `iM_rd_lo`, `iM_rd20`, `iM_rd28`: the frame words of `M0I` (the memory at the loop head);
* `xWrote`: `xM` writes only `[ctx, ctx + 12)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem rd64_byte (m : Memory) (a : BitVec 64) (i : Nat) (h : i < 8) :
    (m.read64 a).extractLsb' (8 * i) 8 = m.read8 (a + BitVec.ofNat 64 i) := by
  have key : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8,
      (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 * i) 8
        = [b0, b1, b2, b3, b4, b5, b6, b7][i]'(by simpa using h) := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_append,
        List.getElem_cons_zero, List.getElem_cons_succ]
      repeat' split
      all_goals first
        | omega
        | congr 1; omega
  unfold Mem.read64
  rw [key]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [BitVec.add_zero]

theorem write8_self {m : Memory} {a : BitVec 64} (h : IsRw m a) : m.write8 a (m.read8 a) = m := by
  obtain ⟨hp, hr⟩ := h
  apply Mem.ext; funext x
  unfold Mem.write8
  dsimp only
  by_cases hx : x = a
  · subst hx
    rw [if_pos rfl]
    unfold Mem.perm at hp; unfold Mem.metaReadable at hr; unfold Mem.read8
    rcases hc : m.cells x with _ | ⟨_ | ⟨q, w⟩, c⟩ <;> rw [hc] at hp hr <;> simp at hp
    have : w.lazyFree = false := by
      simp only [VmMeta.readable, Bool.not_eq_true'] at hr
      exact hr
    show some (some (q, { w with lazyFree := false }), c) = some (some (q, w), c)
    rw [← this]
  · rw [if_neg hx]

theorem write64_self {m : Memory} {a : BitVec 64} (h : Q772.RwN m a 8) :
    m.write64 a (m.read64 a) = m := by
  have e0 : (m.read64 a).extractLsb' 0 8 = m.read8 (a + 0#64) := rd64_byte m a 0 (by omega)
  have e1 : (m.read64 a).extractLsb' 8 8 = m.read8 (a + 1#64) := rd64_byte m a 1 (by omega)
  have e2 : (m.read64 a).extractLsb' 16 8 = m.read8 (a + 2#64) :=
    rd64_byte m a 2 (by omega)
  have e3 : (m.read64 a).extractLsb' 24 8 = m.read8 (a + 3#64) :=
    rd64_byte m a 3 (by omega)
  have e4 : (m.read64 a).extractLsb' 32 8 = m.read8 (a + 4#64) :=
    rd64_byte m a 4 (by omega)
  have e5 : (m.read64 a).extractLsb' 40 8 = m.read8 (a + 5#64) :=
    rd64_byte m a 5 (by omega)
  have e6 : (m.read64 a).extractLsb' 48 8 = m.read8 (a + 6#64) :=
    rd64_byte m a 6 (by omega)
  have e7 : (m.read64 a).extractLsb' 56 8 = m.read8 (a + 7#64) :=
    rd64_byte m a 7 (by omega)
  unfold Mem.write64
  dsimp only
  rw [e0, write8_self (h 0 (by omega)), e1, write8_self (h 1 (by omega)), e2,
    write8_self (h 2 (by omega)), e3, write8_self (h 3 (by omega)), e4, write8_self (h 4 (by omega)),
    e5, write8_self (h 5 (by omega)), e6, write8_self (h 6 (by omega)), e7,
    write8_self (h 7 (by omega))]

theorem off_hi {B : BitVec 64} {i c : Nat} (hB : B.toNat + 0x50 < 2 ^ 64) (hi : i < c)
    (hc : c + 8 ≤ 0x50) : Q772.Off (B + BitVec.ofNat 64 i) (B + BitVec.ofNat 64 c) 8 := by
  unfold Q772.Off
  rw [BitVec.toNat_sub, toNat_add_ofNat_q837l B i (by omega), toNat_add_ofNat_q837l B c (by omega)]
  omega

theorem e28B (B : BitVec 64) : B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 0x28 := by
  rw [BitVec.add_assoc]; rfl

theorem iM_rd_lo {m : Memory} {v : BitVec 5 → BitVec 64} {B : BitVec 64}
    (hB : B.toNat + 0x50 < 2 ^ 64) (i : Nat) (hi : i < 0x20) :
    (iM m v B).read8 (B + BitVec.ofNat 64 i) = m.read8 (B + BitVec.ofNat 64 i) := by
  have off : ∀ c, 0x20 ≤ c → c + 8 ≤ 0x50 → Q772.Off (B + BitVec.ofNat 64 i) (B + BitVec.ofNat 64 c) 8 :=
    fun c h1 h2 => off_hi hB (by omega) h2
  unfold iM
  rw [Q772.read8_write64_off _ _ _ _ (off 0x48 (by omega) (by omega)), e28B,
    Q772.read8_write64_off _ _ _ _ (off 0x28 (by omega) (by omega)),
    Q772.read8_write64_off _ _ _ _ (off 0x20 (by omega) (by omega))]

theorem rd64_of {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 8 → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    m'.read64 a = m.read64 a := rd64_congr h

theorem iM_rd64_lo {m : Memory} {v : BitVec 5 → BitVec 64} {B : BitVec 64}
    (hB : B.toNat + 0x50 < 2 ^ 64) (o : Nat) (ho : o + 8 ≤ 0x20) :
    (iM m v B).read64 (B + BitVec.ofNat 64 o) = m.read64 (B + BitVec.ofNat 64 o) :=
  rd64_of fun j hj => by
    rw [add_ofNat_add_q837l]; exact iM_rd_lo hB (o + j) (by omega)

theorem iM_rd20 {m : Memory} {v : BitVec 5 → BitVec 64} {B : BitVec 64}
    (hB : B.toNat + 0x50 < 2 ^ 64) : (iM m v B).read64 (B + 0x20#64) = v 21#5 := by
  have h : ∀ j, j < 8 → (iM m v B).read8 (B + 0x20#64 + BitVec.ofNat 64 j) =
      (m.write64 (B + 0x20#64) (v 21#5)).read8 (B + 0x20#64 + BitVec.ofNat 64 j) := by
    intro j hj
    have ex : B + 0x20#64 + BitVec.ofNat 64 j = B + BitVec.ofNat 64 (0x20 + j) := add_ofNat_add_q837l B 0x20 j
    rw [ex]
    unfold iM
    rw [Q772.read8_write64_off _ _ _ _ (off_hi hB (c := 0x48) (by omega) (by omega)), e28B,
      Q772.read8_write64_off _ _ _ _ (off_hi hB (c := 0x28) (by omega) (by omega))]
  rw [rd64_congr h]; exact Q772.read64_write64_same _ _ _

theorem iM_rd28 {m : Memory} {v : BitVec 5 → BitVec 64} {B : BitVec 64}
    (hB : B.toNat + 0x50 < 2 ^ 64) : (iM m v B).read64 (B + 0x20#64 + 8#64) = v 22#5 := by
  have h : ∀ j, j < 8 → (iM m v B).read8 (B + 0x20#64 + 8#64 + BitVec.ofNat 64 j) =
      ((m.write64 (B + 0x20#64) (v 21#5)).write64 (B + 0x20#64 + 8#64) (v 22#5)).read8
        (B + 0x20#64 + 8#64 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [e28B, add_ofNat_add_q837l]
    unfold iM
    rw [Q772.read8_write64_off _ _ _ _ (off_hi hB (c := 0x48) (by omega) (by omega)), e28B]
  rw [rd64_congr h]; exact Q772.read64_write64_same _ _ _

/-- `xM` writes only the context's first 12 bytes. -/
theorem xWrote {m : Memory} {B : BitVec 64} (h0 : Q772.RwN m mallocCtxAddr 8)
    (h8 : Q772.RwN m (mallocCtxAddr + 8#64) 4) :
    Q772.Wrote (InRange mallocCtxAddr 12) m (xM m B) := by
  unfold xM; simp only [Mem.writeSized]
  have w1 := Q772.Wrote.w64_q837l (A := InRange mallocCtxAddr 12) (m.read64 (B + 0x48#64))
    (fun i hi => inRange_mono0 i hi) h0
  exact w1.trans_q837l (Q772.Wrote.w32 _ (fun i hi => inRange_mono8 i hi) (w1.rwN h8))
where
  inRange_mono0 (i : Nat) (hi : i < 8) : InRange mallocCtxAddr 12 (mallocCtxAddr + BitVec.ofNat 64 i) := by
    unfold InRange mallocCtxAddr
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  inRange_mono8 (i : Nat) (hi : i < 4) :
      InRange mallocCtxAddr 12 (mallocCtxAddr + 8#64 + BitVec.ofNat 64 i) := by
    unfold InRange mallocCtxAddr
    rw [add_ofNat_add_q837l (0x1011218#64) 8 i, toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega

theorem ctx12_img {a : BitVec 64} (h : InRange mallocCtxAddr 12 a) : InImage a :=
  ctx_image_q837l (by unfold InRange at h ⊢; omega)

theorem ctx12_hs {a : BitVec 64} (h : InRange mallocCtxAddr 12 a) : HeapStatic a :=
  Or.inl (by unfold InRange at h ⊢; omega)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZZE
/-!
# q812 `__malloc_alloc_meta` (Brief R): the memory after the initialization

`Rel p s Tn`: the memory `xM (Tn b).mem B` the initialization leaves (`Tn` as `LI` describes it
after the `auxv` walk, `B = fB (s false).sp`) against the entry memory `(s b).mem`: the same
permissions and VM metadata everywhere, the same bytes off the stack below the entry `sp` and off
`[ctx, ctx + 12)`, the frame words the prologue stored, `ctx.secret` the seed word `sdW s Tn`
(equal in both runs) and `ctx.init_done = 1`. `relOf`: `Rel` from `LIn`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s Tn : Bool → State}

theorem relOf {A : BitVec 64} {E31 : Prop} {n : Nat} (c : AC env p s)
    (hLI : LIn s Tn p.stackLo A E31 n) :
    Rel p s Tn := by
  have h80 := c.sp80_q837l
  have hstk0 := c.stk_q837l false
  have hlo : p.stackLo.toNat + 336 ≤ (s false).sp.toNat := by
    have := hstk0.1; unfold allocMetaStack at this; omega
  have hsp48 : (s false).sp.toNat ≤ 2 ^ 48 := hstk0.2.1
  have hBn : (fB (s false).sp).toNat = (s false).sp.toNat - 0x50 := fB_nat_q837l h80
  have st : ∀ o, o + 8 ≤ 0x50 →
      Q772.InSet (Win (s false).sp 0x50) (fB (s false).sp + BitVec.ofNat 64 o) 8 :=
    fun o ho => win50_set_q837l h80 o ho
  have r : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (s b).mem (fB (s false).sp + BitVec.ofNat 64 o) 8 :=
    fun b o ho => win50 h80 (fun a h => c.winRw b h) o ho
  have wA := fun b => fM_wrote_q837l c b
  have winSb : ∀ a, Win (s false).sp 0x50 a → stackBelow p.stackLo (s false).sp a :=
    fun a h => c.win false h
  dsimp only [LIn] at hLI
  generalize hBe : fB (s false).sp = B at hLI hBn st r wA ⊢
  have hB : B.toNat + 0x50 < 2 ^ 64 := by omega
  have W2 : ∀ b, Q772.Wrote (Win (s false).sp 0x50) (s b).mem
      (((fM (s b) B).write64 (B + 0x20#64) ((fR (s b) B 0#64) 21#5)).write64 (B + 0x20#64 + 8#64)
        ((fR (s b) B 0#64) 22#5)) := fun b => by
    have w1 := (wA b).trans_q837l (Q772.Wrote.w64_q837l ((fR (s b) B 0#64) 21#5) (st 0x20 (by omega))
      ((wA b).rwN (r b 0x20 (by omega))))
    exact w1.trans_q837l (Q772.Wrote.w64_q837l (a := B + 0x20#64 + 8#64) ((fR (s b) B 0#64) 22#5)
      (by rw [e28B]; exact st 0x28 (by omega)) (by rw [e28B]; exact w1.rwN (r b 0x28 (by omega))))
  have W0 : ∀ b, Q772.Wrote (Win (s false).sp 0x50) (s b).mem (M0I s B b) := fun b =>
    (W2 b).trans_q837l (Q772.Wrote.w64_q837l (iSeed B) (st 0x48 (by omega)) ((W2 b).rwN (r b 0x48 (by omega))))
  have tpv : ∀ b a, (Tn b).mem.perm a = (s b).mem.perm a ∧ (Tn b).mem.vmMeta a = (s b).mem.vmMeta a :=
    fun b a => ⟨(hLI.pv b a).1.trans ((W0 b).perm a), (hLI.pv b a).2.trans ((W0 b).vm a)⟩
  have trw : ∀ b a, IsRw (s b).mem a → IsRw (Tn b).mem a := fun b a h => Q772.isRw_congr_q837l (tpv b a) h
  have hctx := fun b => (c.mb_q837l b).1.1
  have r0 : ∀ b, Q772.RwN (Tn b).mem mallocCtxAddr 8 := fun b i hi => trw b _ (u64_rwN_q837l (hctx b).1 i hi)
  have r8 : ∀ b, Q772.RwN (Tn b).mem (mallocCtxAddr + 8#64) 4 := fun b i hi =>
    trw b _ (u32_rwN (hctx b).2.1 i hi)
  have Xw : ∀ b, Q772.Wrote (InRange mallocCtxAddr 12) (Tn b).mem (xM (Tn b).mem B) := fun b =>
    xWrote (r0 b) (r8 b)
  have sbB : ∀ a, (InRange (B + 0x48#64) 8 a ∨ stackBelow p.stackLo B a) →
      stackBelow p.stackLo (s false).sp a := by
    intro a h; unfold stackBelow; rcases h with h | h
    · unfold InRange at h; rw [toNat_add_ofNat_q837l B 0x48 (by omega)] at h; omega
    · unfold stackBelow at h; omega
  have hk : ∀ k, k < 0x50 → (B + BitVec.ofNat 64 k).toNat = B.toNat + k := fun k hk =>
    toNat_add_ofNat_q837l B k (by omega)
  have frm : ∀ b k, k < 0x48 → (xM (Tn b).mem B).read8 (B + BitVec.ofNat 64 k) =
      (M0I s B b).read8 (B + BitVec.ofNat 64 k) := by
    intro b k hk'
    have hx := hk k (by omega)
    have hsb : stackBelow p.stackLo (s false).sp (B + BitVec.ofNat 64 k) := by
      unfold stackBelow; rw [hx]; omega
    rw [(Xw b).rd _ (fun h => ((c.stk_q837l false).2.2 _ hsb).2 (ctx12_img h)),
      hLI.rd b _ (fun h => by
        rcases h with h | h
        · unfold InRange at h; rw [hx, toNat_add_ofNat_q837l B 0x48 (by omega)] at h; omega
        · unfold stackBelow at h; rw [hx] at h; omega)]
  have u0 : ∀ b, U64At (xM (Tn b).mem B) mallocCtxAddr ((Tn b).mem.read64 (B + 0x48#64)) := by
    intro b
    show U64At ((((Tn b).mem.write64 mallocCtxAddr ((Tn b).mem.read64 (B + 0x48#64))).write32
      (mallocCtxAddr + 8#64) ((1#64).truncate 32))) mallocCtxAddr _
    have u := u64_w64_q837l (v := (Tn b).mem.read64 (B + 0x48#64)) (r0 b)
    have w1 := Q772.Wrote.w64_q837l (A := fun _ => True) ((Tn b).mem.read64 (B + 0x48#64))
      (fun _ _ => trivial) (r0 b)
    have w := Q772.Wrote.w32 (A := InRange (mallocCtxAddr + 8#64) 4) ((1#64).truncate 32)
      (fun i hi => inRange_add_q837l (by simp [mallocCtxAddr]) hi) (w1.rwN (r8 b))
    refine bytesAt_wrote w (fun i hi h => ?_) u
    rw [len_leBytes64_q837l] at hi
    unfold InRange mallocCtxAddr at h
    rw [toNat_add_ofNat_q837l _ _ (by simp <;> omega)] at h
    simp at h; omega
  have seq : ∀ b, (Tn b).mem.read64 (B + 0x48#64) = sdW s Tn := by
    intro b
    rw [show sdW s Tn = (Tn false).mem.read64 (B + 0x48#64) by unfold sdW; rw [hBe]]
    cases b
    · rfl
    · exact rd64_congr (fun j hj => (hLI.seed j hj).symm)
  subst hBe
  refine ⟨fun b a => ⟨((Xw b).perm a).trans (tpv b a).1, ((Xw b).vm a).trans (tpv b a).2⟩,
    fun b a h1 h2 => ?_, fun b o ho => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, Xw, trw⟩
  · rw [(Xw b).rd a h2, hLI.rd b a (fun h => h1 (sbB a h)), (W0 b).rd a (fun h => h1 (winSb a h))]
  · rw [rd64_congr (m := M0I s (fB (s false).sp) b)
      (fun j hj => by rw [add_ofNat_add_q837l]; exact frm b (o + j) (by omega))]
    exact iM_rd64_lo hB o ho
  · have ex : ∀ j, fB (s false).sp + 0x20#64 + BitVec.ofNat 64 j = fB (s false).sp + BitVec.ofNat 64 (0x20 + j) :=
      fun j => add_ofNat_add_q837l _ 0x20 j
    rw [rd64_congr (m := M0I s (fB (s false).sp) b)
      (fun j hj => by rw [ex]; exact frm b (0x20 + j) (by omega))]
    exact (iM_rd20 hB).trans (fR_hi_q837l _ _ _ 21#5 (by decide) (by decide) (by decide))
  · rw [rd64_congr (m := M0I s (fB (s false).sp) b)
      (fun j hj => by rw [e28B, add_ofNat_add_q837l]; exact frm b (0x28 + j) (by omega))]
    exact (iM_rd28 hB).trans (fR_hi_q837l _ _ _ 22#5 (by decide) (by decide) (by decide))
  · have := u0 b; rwa [seq b] at this
  · show U32At ((((Tn b).mem.write64 mallocCtxAddr ((Tn b).mem.read64 (fB (s false).sp + 0x48#64))).write32
      (mallocCtxAddr + 8#64) ((1#64).truncate 32))) (mallocCtxAddr + 8#64) _
    have w1 := Q772.Wrote.w64_q837l (A := fun _ => True) ((Tn b).mem.read64 (fB (s false).sp + 0x48#64))
      (fun _ _ => trivial) (r0 b)
    have := u32_w32 ((1#64).truncate 32) (w1.rwN (r8 b))
    have e : (1#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 1 := by decide
    rwa [e] at this

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZZF
/-!
# q812 `__malloc_alloc_meta` (Brief R): the stand-in entry after the initialization

`sP s Tn T`: an entry state at `0x100bb2c` with the memory the initialization leaves
(`xM (Tn b).mem B`), the entry's `sp`, `x19`–`x30` and flags, the registers `x0`–`x18` and `x31`
of the state `T` at `0x100bc10`, and `Tn`'s SIMD registers, `FPSR`, exclusive schedule and OS
state. `pP p SP σ`: `p` with `init_done = 1`, `secret = σ`, and as secrets also `x1`–`x18`, the
SIMD registers other than the low halves of `v8`–`v15`, the flags and the stack below `SP`.
`acP`: `AC env (pP …) (sP …)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem ctxOff {o i : Nat} (h1 : 12 ≤ o + i) (h2 : o + i < 0x3a0) :
    HeapStatic (mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ InRange mallocCtxAddr 12 (mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
  bv_omega

theorem lockOff {i : Nat} (h : i < 4) :
    HeapStatic (mallocLockAddr + BitVec.ofNat 64 i) ∧
      ¬ InRange mallocCtxAddr 12 (mallocLockAddr + BitVec.ofNat 64 i) := by
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
  bv_omega

theorem replOff {i : Nat} (h : i < 4) :
    HeapStatic (mallocReplacedAddr + BitVec.ofNat 64 i) ∧
      ¬ InRange mallocCtxAddr 12 (mallocReplacedAddr + BitVec.ofNat 64 i) := by
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
  bv_omega

theorem ctxRep_init {m m' : Memory} {st : MallocngState} {σ : BitVec 64} (h : CtxRep m st)
    (hp : ∀ a, IsRw m a → m'.perm a = m.perm a) (hv : ∀ a, m'.vmMeta a = m.vmMeta a)
    (hr : ∀ a, HeapStatic a → ¬ InRange mallocCtxAddr 12 a → m'.read8 a = m.read8 a)
    (h0 : U64At m' mallocCtxAddr σ) (h8 : U32At m' (mallocCtxAddr + 0x08#64) (BitVec.ofNat 32 1)) :
    CtxRep m' { st with initDone := 1, secret := σ } := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨h0, h8, bytes_tr hp hv ?_ c3, bytes_tr hp hv ?_ c4, bytes_tr hp hv ?_ c5,
    bytes_tr hp hv ?_ c6, bytes_tr hp hv ?_ c7, bytes_tr hp hv ?_ c8, bytes_tr hp hv ?_ c9,
    bytes_tr hp hv ?_ c10, bytes_tr hp hv ?_ c11, fun sc hsc => bytes_tr hp hv ?_ (c12 sc hsc),
    fun sc hsc => bytes_tr hp hv ?_ (c13 sc hsc), fun i hi => bytes_tr hp hv ?_ (c14 i hi),
    fun i hi => bytes_tr hp hv ?_ (c15 i hi), bytes_tr hp hv ?_ c16, bytes_tr hp hv ?_ c17,
    bytes_tr hp hv ?_ c18, bytes_tr hp hv ?_ c19, bytes_tr hp hv ?_ c20⟩
  all_goals
    intro i hi
    simp only [len_leBytes64_q837l, len_leBytes32_q837l, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    first
      | exact hr _ (ctxOff (by omega) (by omega)).1 (ctxOff (by omega) (by omega)).2
      | exact hr _ (lockOff (by omega)).1 (lockOff (by omega)).2
      | exact hr _ (replOff (by omega)).1 (replOff (by omega)).2

theorem ctx12_split {a : BitVec 64} (h : InRange mallocCtxAddr 12 a) :
    (∃ k, k < 8 ∧ a = mallocCtxAddr + BitVec.ofNat 64 k) ∨
      ∃ k, k < 4 ∧ a = mallocCtxAddr + 0x08#64 + BitVec.ofNat 64 k := by
  unfold InRange mallocCtxAddr at h
  have e : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl
  rw [e] at h
  by_cases h8 : a.toNat < 0x1011218 + 8
  · left
    refine ⟨a.toNat - 0x1011218, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    unfold mallocCtxAddr; rw [toNat_add_ofNat_q837l _ _ (by rw [e]; omega), e]; omega
  · right
    refine ⟨a.toNat - 0x1011220, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    unfold mallocCtxAddr; rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by rw [e]; omega), e]; omega

/-- Two memories with the same seed word and `init_done` agree on `[ctx, ctx + 12)`. -/
theorem ctx12_eq {m m' : Memory} {σ : BitVec 64} {v : BitVec 32} (h0 : U64At m mallocCtxAddr σ)
    (h8 : U32At m (mallocCtxAddr + 0x08#64) v) (h0' : U64At m' mallocCtxAddr σ)
    (h8' : U32At m' (mallocCtxAddr + 0x08#64) v) {a : BitVec 64}
    (h : InRange mallocCtxAddr 12 a) : m.read8 a = m'.read8 a := by
  rcases ctx12_split h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · have hk' : k < (leBytes64 σ).length := by rw [len_leBytes64_q837l]; exact hk
    exact (h0 k hk').2.trans (h0' k hk').2.symm
  · have hk' : k < (leBytes32 v).length := by rw [len_leBytes32_q837l]; exact hk
    exact (h8 k hk').2.trans (h8' k hk').2.symm

theorem varoom_pv {m m' : Memory} {k B : Nat} (hp : ∀ a, m'.perm a = m.perm a)
    (h : VaRoom m k B) : VaRoom m' k B := by
  obtain ⟨I, T, ⟨ivs, h1, h2, h3⟩, h4⟩ := h
  exact ⟨I, T, ⟨ivs, h1, h2, fun a ha hm => h3 a ha (by rw [← hp]; exact hm)⟩, h4⟩

theorem vml_nctx {a : BitVec 64} (h : InVmlock a) : ¬ InRange mallocCtxAddr 12 a := by
  simp only [InVmlock, vmlockAddr, InRange, mallocCtxAddr] at h ⊢
  bv_omega

theorem libc_nctx {a : BitVec 64} (h : InRange libcAddr 0x68 a) : ¬ InRange mallocCtxAddr 12 a := by
  simp only [InRange, libcAddr, mallocCtxAddr] at h ⊢
  bv_omega

theorem libc3_in : InRange libcAddr 0x68 (libcAddr + 3#64) := by
  simp only [InRange, libcAddr]; bv_omega

section
variable {env : HeapEnv} {p : MArgs} {s Tn T : Bool → State}

theorem sP_pv (R : Rel p s Tn) (b : Bool) (a : BitVec 64) :
    (sP s Tn T b).mem.perm a = (s b).mem.perm a ∧ (sP s Tn T b).mem.vmMeta a = (s b).mem.vmMeta a :=
  R.pv b a

theorem sP_rd (R : Rel p s Tn) (b : Bool) (a : BitVec 64)
    (h1 : ¬ stackBelow p.stackLo (s false).sp a) (h2 : ¬ InRange mallocCtxAddr 12 a) :
    (sP s Tn T b).mem.read8 a = (s b).mem.read8 a :=
  R.rd b a h1 h2

theorem sP_hi (b : Bool) (j : BitVec 5) (h1 : 19 ≤ j.toNat) (h2 : j.toNat ≤ 30) :
    (sP s Tn T b).regs.read j = (s b).regs.read j := by
  show (sPR s T b).regs j = _
  unfold sPR; dsimp only
  rw [if_pos ⟨h1, h2⟩]

theorem sP_lo (b : Bool) (j : BitVec 5) (h : ¬ (19 ≤ j.toNat ∧ j.toNat ≤ 30)) :
    (sP s Tn T b).regs.read j = (T b).regs.read j := by
  show (sPR s T b).regs j = _
  unfold sPR; dsimp only
  rw [if_neg h]

/-- The stand-in is an entry of `__malloc_alloc_meta` for `pP`. -/
theorem acP {A : BitVec 64} {n : Nat} (c : AC env p s) (h0 : p.st.initDone = 0)
    (hLI : LIn s Tn p.stackLo A (¬ p.sec.regs 31) n) (R : Rel p s Tn)
    (hT0 : ∀ b, (T b).regs.read 0#5 = 0#64)
    (hT31 : ¬ p.sec.regs 31 → (T false).regs.read 31 = (T true).regs.read 31) :
    AC env (pP p (s false).sp (sdW s Tn)) (sP s Tn T) := by
  have hstk0 := c.stk_q837l false
  have nsb : ∀ a, InImage a → ¬ stackBelow p.stackLo (s false).sp a := fun a hi hs =>
    ((c.stk_q837l false).2.2 a hs).2 hi
  have spv : ∀ b a, (sP s Tn T b).mem.perm a = (s b).mem.perm a ∧
      (sP s Tn T b).mem.vmMeta a = (s b).mem.vmMeta a := fun b a => sP_pv R b a
  have srd : ∀ b a, ¬ stackBelow p.stackLo (s false).sp a → ¬ InRange mallocCtxAddr 12 a →
      (sP s Tn T b).mem.read8 a = (s b).mem.read8 a := fun b a h1 h2 => sP_rd R b a h1 h2
  have hos : ∀ b, (sP s Tn T b).os = (s b).os := fun b => hLI.os b
  have hsi := c.si_q837l
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := i7 h0
  have pre : ∀ b, APre env (pP p (s false).sp (sdW s Tn)) (sP s Tn T b) := by
    intro b
    obtain ⟨hrep, hsep, habs, hlive, hstart, hanon, hoth, hair, hreg, hcnt, hfl, hl3, hl48⟩ := c.mb_q837l b
    obtain ⟨hctx, hma, hfm, hgr, hav, hbrk, hbs⟩ := hrep
    have hL : p.L = [] := (hstart h0).1
    refine ⟨⟨Nat.le_refl 1, i2, i3, i4, i5, i6, fun h => absurd h Nat.one_ne_zero, i8,
      i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, i25, i26, i27,
      i28⟩, fun i hi => ?_, ⟨⟨?_, fun ma hma' => ?_, fun i hi => ?_, fun g hg => ?_, fun i hi => ?_,
      by rw [hos b]; exact hbrk, by rw [hos b]; exact hbs⟩, hsep, habs, ⟨hlive.1, fun e he => ?_⟩,
      fun h => absurd h Nat.one_ne_zero, fun g hg => ?_, fun a ha => ?_, hair,
      fun a ha => ?_, hcnt, hfl, ?_, ?_⟩, ⟨fun a ha => ?_, fun h => ?_, fun a ha => ?_⟩,
      ⟨(c.stk_q837l b).1, (c.stk_q837l b).2.1, fun a ha => ⟨Q772.isRw_congr_q837l (spv b a) ((c.stk_q837l b).2.2 a ha).1,
        ((c.stk_q837l b).2.2 a ha).2⟩⟩, fun h => ?_⟩
    · have : i < 4096 * p.st.availMetaAreas := hi
      rw [z3] at this; omega
    · exact ctxRep_init hctx (fun a _ => (spv b a).1) (fun a => (spv b a).2)
        (fun a hs hn => srd b a (nsb a (heapStatic_image hs)) hn) (R.sec b) (R.ini b)
    · have : ma ∈ p.st.metaAreas := hma'
      rw [z5] at this; simp at this
    · have : i < p.st.freeMetaRing.length := hi
      rw [z1] at this; simp at this
    · have : g ∈ p.st.groups := hg
      rw [z6] at this; simp at this
    · have : i < 4096 * p.st.availMetaAreas := hi
      rw [z3] at this; omega
    · have : e ∈ p.L := he
      rw [hL] at this; simp at this
    · have : g ∈ p.st.groups := hg
      rw [z6] at this; simp at this
    · rw [(spv b a).1]; exact hoth a ha
    · rw [(spv b a).1]; exact hreg a ha
    · rw [srd b _ (nsb _ (libc_image libc3_in)) (libc_nctx libc3_in)]; exact hl3
    · rw [readLe_congr 8 _ (fun j hj => srd b _ (nsb _ (libc_image (libc_in j 48 (by omega))))
        (libc_nctx (libc_in j 48 (by omega))))]
      exact hl48
    · rcases ha with ha | ha
      · exact (c.sec b).1 a ha
      · exact Or.inr ((c.sec b).2.2 a (by rw [c.sp b]; exact ha))
    · rcases h with h | ⟨h, -⟩
      · exact (c.sec b).2.1 h
      · exact absurd h (by decide)
    · exact (c.sec b).2.2 a ha
    · obtain ⟨a1, a2, a3, a4⟩ := c.short_q837l b h
      refine ⟨?_, a2, a3, varoom_pv (fun a => (spv b a).1) a4⟩
      show 8192 ≤ (sP s Tn T b).os.physMemAvail
      rw [hos b]; exact a1
  refine ⟨fun b => rfl, fun b => hLI.run b, fun b => ?_, fun b => ?_, fun b => hLI.dit b,
    fun b => c.al b, fun b => ?_, pre, ?_⟩
  · exact iLo (s := Tn b) (s' := sP s Tn T b) (hLI.ld b) (R.xw b)
      (fun x hx => heapStatic_not_got (ctx12_hs hx))
      (fun x hx => R.trw b x (ctx_rw_q837l (c.mb_q837l b).1.1 (ctx12_hs hx)))
  · refine ⟨hLI.tp b, fun a ha => Q772.isRw_congr_q837l (spv b a) ((c.eok b).2.1 a ha), fun a ha => ?_⟩
    rw [srd b a (nsb a (Q812CF4.vmlock_img ha)) (vml_nctx ha)]
    exact (c.eok b).2.2 a ha
  · rw [sP_hi b 30 (by decide) (by decide)]; exact c.ra b
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => (spv false a).1.trans ((c.low.2.2.2.2.1 a).trans (spv true a).1.symm),
      fun a => (spv false a).2.trans ((c.low.2.2.2.2.2.1 a).trans (spv true a).2.symm),
      fun a ha => ?_, c.low.2.2.2.2.2.2.2.1, rfl, (hLI.tp false).trans (hLI.tp true).symm,
      hLI.xfp, (hLI.dit false).trans (hLI.dit true).symm, hLI.xex,
      (hLI.run false).trans (hLI.run true).symm, ?_⟩
    · simp only [pP, secP, not_or, not_and, Decidable.not_not] at hi
      by_cases h19 : 19 ≤ i.toNat ∧ i.toNat ≤ 30
      · rw [sP_hi false i h19.1 h19.2, sP_hi true i h19.1 h19.2]; exact c.low.1 i hi.1
      · rw [sP_lo false i h19, sP_lo true i h19]
        by_cases h31 : i = 31#5
        · subst h31; exact hT31 hi.1
        · have : i = 0#5 := hi.2 (by
            have := i.isLt
            have h31' : i.toNat ≠ 31 := fun e => h31 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
            omega)
          subst this; rw [hT0, hT0]
    · simp only [pP, secP, not_or, Decidable.not_not] at hi
      exact (hLI.vl false i hi.2.1 hi.2.2).trans ((c.low.2.1 i hi.1).trans
        (hLI.vl true i hi.2.1 hi.2.2).symm)
    · simp only [pP, secP, not_or] at ha
      by_cases hc : InRange mallocCtxAddr 12 a
      · exact ctx12_eq (R.sec false) (R.ini false) (R.sec true) (R.ini true) hc
      · rw [srd false a ha.2 hc, srd true a ha.2 hc]; exact c.low.2.2.2.2.2.2.1 a ha.1
    · show Arm64Ct.OsLowEq (Tn false).os (Tn true).os
      rw [hLI.os false, hLI.os true]; exact c.os_q837l

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZZG
/-!
# q812 `__malloc_alloc_meta` (Brief R): the first call, and the contract

The first call (`init_done = 0`) runs the initialization (`initRun`), stores `ctx.secret` and
`ctx.init_done` and reaches `0x100bc10` (`bb48Run`) in the state `T2`. From there it runs as a
later call (`init_done = 1`) entered at the stand-in entry `sP s Tn T2` with parameters
`pP p sp σ` (`acP`), with `x30` dead: `slowKX_all`. `qaBack` maps the stand-in's stop condition
back to the real entry's; `trConv` moves the run's stop predicate (it depends on `x30` and `sp`
only). `initK` assembles this and `ChachaPolyCt.ml2_allocMetaOk_v3_dev` is the contract.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem addz (B : BitVec 64) : B + BitVec.ofNat 64 0 = B := by simp

theorem tn5 {j : BitVec 5} {c : Nat} (h : ¬ j = BitVec.ofNat 5 c) (hc : c < 32) : j.toNat ≠ c :=
  fun e => h (BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_ofNat]; omega))

theorem nt5 {j : BitVec 5} {c : Nat} (h : j.toNat ≠ c) (hc : c < 32) : ¬ j = BitVec.ofNat 5 c :=
  fun e => h (by rw [e, BitVec.toNat_ofNat]; omega)

/-- A run's stop predicate depends only on the entry's `x30` and `sp`. -/
theorem trConv {k : State → State} {s s' S : Bool → State} {Q Q' : (Bool → State) → Prop}
    (h30 : ∀ b, (s' b).regs.read 30 = (s b).regs.read 30) (hsp : ∀ b, (s' b).sp = (s b).sp)
    (hQ : ∀ S', Q' S' → Q S') (h : TR k s' S Q') : TR k s S Q := by
  have e : ∀ b, Arm64Ct.NStop InMain (s' b) = Arm64Ct.NStop InMain (s b) := fun b => by
    funext u; unfold Arm64Ct.NStop Arm64Ct.CallStop; rw [h30 b, hsp b]
  obtain ⟨tr, S', h1, h2, h3⟩ := h
  refine ⟨tr, S', fun b => ?_, h2, hQ _ h3⟩
  have := h1 b
  dsimp only at this ⊢
  rw [e b] at this
  exact this

section
variable {env : HeapEnv} {p : MArgs} {s Tn T : Bool → State}

theorem lowP {σ : BitVec 64} {x y : State}
    (h : Arm64Ct.LowEq (mSecOut (pP p (s false).sp σ) (fun i => i = 0#5) (sP s Tn T false)) x y) :
    Arm64Ct.LowEq (mSecOut p (fun i => i = 0#5) (s false)) x y := by
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, rest⟩ := h
  refine ⟨fun i hi => lr i ?_, fun i hi => lvl i ?_, lvh, lf, lp, lv, fun a ha => lm a ?_, rest⟩
  · simp only [mSecOut, Arm64Ct.Secrets.afterCall, pP, secP, ne_eq] at hi ⊢
    exact fun h => hi (h.elim id Or.inr)
  · simp only [mSecOut, Arm64Ct.Secrets.afterCall, pP, secP] at hi ⊢
    exact fun h => hi (h.elim id Or.inr)
  · simp only [mSecOut, Arm64Ct.Secrets.afterCall, pP, secP, sP] at ha ⊢
    exact fun h => ha (h.elim id Or.inr)

theorem apBack {A : BitVec 64} {E31 : Prop} {n : Nat} {σ : BitVec 64} (c : AC env p s)
    (hLI : LIn s Tn p.stackLo A E31 n) (R : Rel p s Tn) (b : Bool) {w : MOut} {u : State}
    (h : APost env (pP p (s false).sp σ) w (sP s Tn T b) u) : APost env p w (s b) u := by
  have hos : (sP s Tn T b).os = (s b).os := hLI.os b
  have pv : ∀ a, (sP s Tn T b).mem.perm a = (s b).mem.perm a ∧
      (sP s Tn T b).mem.vmMeta a = (s b).mem.vmMeta a := fun a => R.pv b a
  obtain ⟨⟨a1, a2, a3, o1, o2, o3, o4, o5, o6, o7⟩, i1, i2, i3, g, mg, ams, u1, u2, ir⟩ := h
  obtain ⟨b1, b2, b3, b4, b5⟩ := a1
  refine ⟨⟨⟨b1, b2.trans (sP_hi b 30 (by decide) (by decide)), b3,
      fun i h1 h2 => (b4 i h1 h2).trans (sP_hi b i h1 (by omega)),
      fun i h1 h2 => (b5 i h1 h2).trans (hLI.vl b i h1 h2)⟩, fun a ha => ?_,
      fun a ha => ⟨(a3 a ha).1.trans (pv a).1, (a3 a ha).2.trans (pv a).2⟩,
      by rw [← hos]; exact o1, by rw [← hos]; exact o2, by rw [← hos]; exact o3,
      by rw [← hos]; exact o4, by rw [← hos]; exact o5, by rw [← hos]; exact o6,
      by rw [← hos]; exact o7⟩, i1, i2, i3, ?_, ?_, ams, u1, u2,
      fun a ha => (ir a ha).imp id (fun h => (pv a).1.symm.trans h)⟩
  · have ha' : ¬ MFp p.L (pP p (s false).sp σ).st p.rs p.fl p.stackLo (sP s Tn T b) a := by
      intro h
      apply ha
      rcases h with h | h | ⟨h1, h2⟩ | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨(pv a).1.symm.trans h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨e1, e2, e3⟩ := a2 a ha'
    refine ⟨e1.trans (pv a).1, e2.trans (pv a).2, e3.trans (R.rd b a ?_ ?_)⟩
    · rw [← c.sp b]; exact fun h => ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact fun hc => ha (Or.inr (Or.inl (ctx12_hs hc)))
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := g
    refine ⟨?_, fun a ha => ?_, fun a ha => m3 a ha, m4, m5, m6, m7, m8⟩
    · rw [m1]
      show (sP s Tn T b).os.physMemAvail + _ = (s b).os.physMemAvail + _
      rw [hos]; rfl
    · rcases m2 a ha with h | h
      · left; rw [← (pv a).1]; exact h
      · exact Or.inr h
  · obtain ⟨ivs, l1, l2, l3⟩ := mg
    refine ⟨ivs, l1, l2, fun a ha => ?_⟩
    rcases l3 a ha with h | h
    · left; rw [← (pv a).1]; exact h
    · exact Or.inr h

theorem qaBack {A : BitVec 64} {E31 : Prop} {n : Nat} (c : AC env p s)
    (hLI : LIn s Tn p.stackLo A E31 n) (R : Rel p s Tn) {S' : Bool → State}
    (h : QA env (pP p (s false).sp (sdW s Tn)) (sP s Tn T) S') : QA env p s S' := by
  have nsb : ∀ a, InImage a → ¬ stackBelow p.stackLo (s false).sp a := fun a hi hs =>
    ((c.stk_q837l false).2.2 a hs).2 hi
  obtain ⟨hcs, hl0, hl1, w, hlow, hb⟩ := h
  refine ⟨fun b => ?_, hl0, hl1, w, lowP hlow, fun b => ?_⟩
  · rcases hcs b with ⟨h1, h2, h3⟩ | h
    · exact Or.inl ⟨h1, h2.trans (sP_hi b 30 (by decide) (by decide)), h3⟩
    · exact Or.inr h
  · obtain ⟨⟨k1, k2, k3⟩, hd, hpost⟩ := hb b
    refine ⟨⟨k1.trans ((hLI.tp b).trans (c.eok b).1.symm), fun a ha => ?_, fun a ha => ?_⟩,
      hd.trans ((hLI.dit b).trans (c.dit b).symm), apBack c hLI R b hpost⟩
    · exact ⟨(k2 a ha).1.trans (R.pv b a).1, (k2 a ha).2.trans (R.pv b a).2⟩
    · rw [k3 a ha]
      exact R.rd b a (nsb a (Q812W2.img_frozen ha))
        (fun hc => heapStatic_not_frozen (ctx12_hs hc) ha)

/-- The context after the initialization. -/
theorem ctxX (c : AC env p s) (R : Rel p s Tn) (b : Bool) :
    CtxRep (xM (Tn b).mem (fB (s false).sp)) { p.st with initDone := 1, secret := sdW s Tn } := by
  have nsb : ∀ a, InImage a → ¬ stackBelow p.stackLo (s false).sp a := fun a hi hs =>
    ((c.stk_q837l false).2.2 a hs).2 hi
  exact ctxRep_init (c.mb_q837l b).1.1 (fun a _ => (R.pv b a).1) (fun a => (R.pv b a).2)
    (fun a hs hn => R.rd b a (nsb a (heapStatic_image hs)) hn) (R.sec b) (R.ini b)

/-- The state at `0x100bc10` against the stand-in entry. -/
theorem svP (c : AC env p s) (R : Rel p s Tn) (hz : p.st.availMetaCount = 0)
    {T2 : Bool → State} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hT2 : ∀ b, SV (Tn b) (T2 b) 0x100bc10#64 (fB (s false).sp) (xM (Tn b).mem (fB (s false).sp))
      (v b) (ps b) (Tn b).os)
    (a0 : ∀ b, (T2 b).regs.read 0#5 = 0#64) (a1 : ∀ b, (T2 b).regs.read 1#5 = 0x1011218#64)
    (a19 : ∀ b, (T2 b).regs.read 19#5 = 0#64) (a20 : ∀ b, (T2 b).regs.read 20#5 = 0x1011000#64)
    (a29 : ∀ b, (T2 b).regs.read 29#5 = fB (s false).sp)
    (amid : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j.toNat ≤ 28 → (T2 b).regs.read j = (s b).regs.read j)
    (b : Bool) :
    SV (sP s Tn T2 b) (T2 b) 0x100bc10#64 (fB (s false).sp) (fM (sP s Tn T2 b) (fB (s false).sp))
      (upd (upd (upd (fRX (sP s Tn T2 b) ((T2 b).regs.read 30) (fB (s false).sp) 1#64) 1#5
        0x1011218#64) 19#5 0#64) 0#5 (BitVec.ofNat 64 p.st.availMetaCount)) none
      (sP s Tn T2 b).os := by
  have rr : ∀ o, o + 8 ≤ 0x50 →
      Q772.RwN (xM (Tn b).mem (fB (s false).sp)) (fB (s false).sp + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => Q772.isRw_congr_q837l (R.pv b _) (win50 c.sp80_q837l (fun a h => c.winRw b h) o ho i hi)
  have f := fM_rd_q837l (s b) (fB (s false).sp)
  have q : fB (s false).sp + 0x10#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x18 :=
    add_ofNat_add_q837l _ 0x10 8
  have w0 : (xM (Tn b).mem (fB (s false).sp)).read64 (fB (s false).sp) = (s b).regs.read 29 := by
    have := R.fr b 0 (by omega)
    rw [addz] at this
    exact this.trans f.1
  have w8 : (xM (Tn b).mem (fB (s false).sp)).read64 (fB (s false).sp + 8#64) =
      (s b).regs.read 30 := (R.fr b 8 (by omega)).trans f.2.1
  have w16 : (xM (Tn b).mem (fB (s false).sp)).read64 (fB (s false).sp + 0x10#64) =
      (s b).regs.read 19 := (R.fr b 0x10 (by omega)).trans f.2.2.1
  have w24 : (xM (Tn b).mem (fB (s false).sp)).read64 (fB (s false).sp + 0x10#64 + 8#64) =
      (s b).regs.read 20 := by
    rw [q]; exact (R.fr b 0x18 (by omega)).trans (by rw [← q]; exact f.2.2.2)
  have r0 := rr 0 (by omega)
  rw [addz] at r0
  have r24 := rr 0x18 (by omega)
  rw [← q] at r24
  have hm : fM (sP s Tn T2 b) (fB (s false).sp) = xM (Tn b).mem (fB (s false).sp) := by
    unfold fM
    rw [show (sP s Tn T2 b).mem = xM (Tn b).mem (fB (s false).sp) from rfl,
      sP_hi b 29 (by decide) (by decide), sP_hi b 30 (by decide) (by decide),
      sP_hi b 19 (by decide) (by decide), sP_hi b 20 (by decide) (by decide),
      ← w0, write64_self r0, ← w8, write64_self (rr 8 (by omega)), ← w16,
      write64_self (rr 0x10 (by omega)), ← w24, write64_self r24]
  refine ⟨(hT2 b).pc, (hT2 b).sp, (hT2 b).mem.trans hm.symm, fun j => ?_, (fun _ h => by cases h),
    (hT2 b).vregs, (hT2 b).status, (hT2 b).dit, (hT2 b).tp, (hT2 b).fpsr, (hT2 b).excl,
    (hT2 b).os, by rw [hm]; exact (hT2 b).code⟩
  by_cases e0 : j = 0#5
  · subst e0; simp [upd, hz, a0 b]
  by_cases e1 : j = 1#5
  · subst e1; simp [upd, a1 b]
  by_cases e19 : j = 19#5
  · subst e19; simp [upd, a19 b]
  by_cases e20 : j = 20#5
  · subst e20; simp [upd, fRX, fR, a20 b]
  by_cases e29 : j = 29#5
  · subst e29; simp [upd, fRX, fR, a29 b]
  by_cases e30 : j = 30#5
  · subst e30; simp [upd, fRX, fR]
  simp [upd, fRX, fR, e0, e1, e19, e20, e29, e30]
  have t19 := tn5 e19 (by omega)
  have t20 := tn5 e20 (by omega)
  have t29 := tn5 e29 (by omega)
  have t30 := tn5 e30 (by omega)
  by_cases hmid : 21 ≤ j.toNat ∧ j.toNat ≤ 28
  · rw [sP_hi b j (by omega) (by omega)]; exact amid b j hmid.1 hmid.2
  · rw [sP_lo b j (by omega)]

end

/-- The first call's initialization and the rest of its run. -/
theorem initK {k : State → State} (hk : KernelOk k) {env : HeapEnv} :
    ∀ p s, InitK k env p s := by
  intro p s c h0 T hT
  refine initRun hk c h0 T hT (fun A n Tn Tf hLI hTf => ?_)
  have R : Rel p s Tn := relOf c hLI
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, -⟩ := c.si_q837l
  obtain ⟨z1, z2, -⟩ := i7 h0
  refine bb48Run (E := Tn) hTf (fun b => c.hlt_q837l b) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun T2 hT2 => ?_)
  · simp only [upd]
    have := hLI.rhi b 20#5 (by decide) (by decide)
    simp only [iV, fR, upd] at this
    exact this
  · have h := ctxX c R b
    dsimp only [CtxRep] at h
    obtain ⟨-, -, -, h4, -⟩ := h
    simp only [z1, List.headD] at h4
    exact h4
  · have h := ctxX c R b
    dsimp only [CtxRep] at h
    obtain ⟨-, -, -, -, -, h6, -⟩ := h
    simp only [z2] at h6
    exact h6
  have a0 : ∀ b, (T2 b).regs.read 0#5 = 0#64 := fun b => by rw [(hT2 b).regs]; simp [upd]
  have a1 : ∀ b, (T2 b).regs.read 1#5 = 0x1011218#64 := fun b => by
    rw [(hT2 b).regs]; simp [upd]
  have a19 : ∀ b, (T2 b).regs.read 19#5 = 0#64 := fun b => by rw [(hT2 b).regs]; simp [upd]
  have a20 : ∀ b, (T2 b).regs.read 20#5 = 0x1011000#64 := fun b => by
    rw [(hT2 b).regs]; simp [upd]
    have := hLI.rhi b 20#5 (by decide) (by decide)
    simp [iV, fR, upd] at this
    exact this
  have a29 : ∀ b, (T2 b).regs.read 29#5 = fB (s false).sp := fun b => by
    rw [(hT2 b).regs]; simp [upd]
    have := hLI.rhi b 29#5 (by decide) (by decide)
    simp [iV, fR, upd] at this
    exact this
  have amid : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j.toNat ≤ 28 →
      (T2 b).regs.read j = (s b).regs.read j := fun b j h1 h2 => by
    rw [(hT2 b).regs]
    by_cases e21 : j = 21#5
    · subst e21; have := R.f20 b; simp [upd] at this ⊢; exact this
    by_cases e22 : j = 22#5
    · subst e22; have := R.f28 b; simp [upd] at this ⊢; exact this
    have e0 := nt5 (j := j) (c := 0) (by omega) (by omega)
    have e1 := nt5 (j := j) (c := 1) (by omega) (by omega)
    have e2 := nt5 (j := j) (c := 2) (by omega) (by omega)
    have e19 := nt5 (j := j) (c := 19) (by omega) (by omega)
    simp [upd, e0, e1, e2, e19, e21, e22]
    rw [hLI.rhi b j (by omega) (by omega)]
    have e20 := nt5 (j := j) (c := 20) (by omega) (by omega)
    have e29 := nt5 (j := j) (c := 29) (by omega) (by omega)
    have e30 := nt5 (j := j) (c := 30) (by omega) (by omega)
    simp [iV, upd, fR, e0, e1, e19, e20, e21, e22, e29, e30]
  have hT31 : ¬ p.sec.regs 31 → (T2 false).regs.read 31 = (T2 true).regs.read 31 := fun h => by
    rw [(hT2 false).regs, (hT2 true).regs]; simp [upd]
    exact hLI.r31 h
  refine trConv (s' := sP s Tn T2) (Q' := QA env (pP p (s false).sp (sdW s Tn)) (sP s Tn T2))
    (fun b => sP_hi b 30 (by decide) (by decide)) (fun b => rfl)
    (fun S' h => qaBack (T := T2) c hLI R h) ?_
  exact slowKX_all hk (pP p (s false).sp (sdW s Tn)) (sP s Tn T2) (acP c h0 hLI R a0 hT31) rfl z1 z2
    (fun b => (T2 b).regs.read 30) T2
    (fun b => svP c R z2 hT2 a0 a1 a19 a20 a29 amid b)

end Q812AM3

open ChachaPolyCt
end

section
-- module Solutions.Q837L.Q812.AllocMetaV4_A
/-!
# q812 `__malloc_alloc_meta`, v4 (Brief R): the strengthened stop `QA4`

`QA4` is `QA` with the last postcondition conjunct of `ml2_allocMetaOk_v4` (no `meta_area`
page carved: reservations and shift unchanged) on the same witness. `finalA4`, `finNS4`,
`popFin4`, `doneA4`: copies of `finalA`, `finNS`, `popFin`, `doneA` for `QA4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM4

open Q812AM3
open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

theorem apost4_of {env : HeapEnv} {p : MArgs} {w : MOut} {s₀ s : State}
    (h : APost env p w s₀ s)
    (hx : metaShort p.st 1 = false → w.rs = p.rs ∧ w.st.metaAllocShift = p.st.metaAllocShift) :
    APost4 env p w s₀ s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hx⟩

theorem qa4_of_qa {env : HeapEnv} {p : MArgs} {s S' : Bool → State}
    (hm : metaShort p.st 1 = true) (h : QA env p s S') : QA4 env p s S' := by
  obtain ⟨h1, h2, h3, w, h4, h5⟩ := h
  exact ⟨h1, h2, h3, w, h4, fun b => ⟨(h5 b).1, (h5 b).2.1,
    apost4_of (h5 b).2.2 fun hf => absurd (hm.symm.trans hf) (by decide)⟩⟩

theorem tr_qa4 {k : State → State} {env : HeapEnv} {p : MArgs} {s T : Bool → State}
    (hm : metaShort p.st 1 = true) (h : TR k s T (QA env p s)) : TR k s T (QA4 env p s) := by
  obtain ⟨tr, S', h1, h2, h3⟩ := h
  exact ⟨tr, S', h1, h2, qa4_of_qa hm h3⟩

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- `QA` at a return. -/
theorem finalA4 (c : AC env p s) {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState} (w : MOut)
    (hT : ∀ b, Q812L2.SV (s b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (O b))
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → r b j = (s b).regs.read j)
    (hr0 : r false 0#5 = r true 0#5)
    (himg : ∀ b a, InImage a → (M b).perm a = (s b).mem.perm a ∧
      (M b).vmMeta a = (s b).mem.vmMeta a ∧ (¬ HeapStatic a → (M b).read8 a = (s b).mem.read8 a))
    (hfz : ∀ b a, ¬ InImage a → ¬ Ag (s b).mem (M b) a → ∀ q, (s b).mem.perm a = some q →
      q.frozen = false)
    (hpe : ∀ a, (M false).perm a = (M true).perm a)
    (hve : ∀ a, (M false).vmMeta a = (M true).vmMeta a)
    (hML : ∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a →
      (M false).read8 a = (M true).read8 a)
    (hos : Arm64Ct.OsLowEq (O false) (O true))
    (hpost : ∀ b, APost env p w (s b) (T b))
    (hx : metaShort p.st 1 = false → w.rs = p.rs ∧ w.st.metaAllocShift = p.st.metaAllocShift) :
    QA4 env p s T := by
  have hld : ∀ b, ImageLoaded (T b) := fun b => by
    refine imageLoaded_img (c.ld b) (fun a ha => ?_) (fun a ha hn => ?_)
      (fun a ha => ctx_rw_q837l (c.mb_q837l b).1.1 ha)
    · rw [(hT b).mem]; exact himg b a ha
    · rw [(hT b).mem] at hn; exact hfz b a ha hn
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
  refine ⟨fun b => Or.inl ⟨(hT b).status, (hT b).pc, (hT b).sp⟩, hld false, hld true, w, ?_,
    fun b => ?_⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hT false).regs, (hT true).regs]
      simp only [mSecOut, Arm64Ct.Secrets.afterCall, not_or, not_and, Decidable.not_not] at hi
      by_cases h19 : 19 ≤ i.toNat
      · rw [hr false i h19, hr true i h19]; exact lr i hi.1
      · have : i = 0#5 := hi.2 (by omega)
        subst this; exact hr0
    · rw [(hT false).vregs, (hT true).vregs]
      simp only [mSecOut, Arm64Ct.Secrets.afterCall, not_or, Decidable.not_not] at hi
      exact lvl i hi.1
    · rw [(hT false).mem, (hT true).mem]; exact hpe a
    · rw [(hT false).mem, (hT true).mem]; exact hve a
    · rw [(hT false).mem, (hT true).mem]; exact hML a ha
    · rw [(hT false).sp, (hT true).sp]; exact lsp
    · rw [(hT false).pc, (hT true).pc]; exact lr 30 (c.sec false).2.1
    · rw [(hT false).tp, (hT true).tp]; exact ltp
    · rw [(hT false).fpsr, (hT true).fpsr]; exact lfp
    · rw [(hT false).dit, (hT true).dit]
    · rw [(hT false).excl, (hT true).excl]; exact lex
    · rw [(hT false).status, (hT true).status]
    · rw [(hT false).os, (hT true).os]; exact hos
  · have h := hT b
    refine ⟨⟨h.tp, fun a ha => ?_, fun a ha => ?_⟩, by rw [h.dit, c.dit b], apost4_of (hpost b) hx⟩
    · rw [h.mem]; exact ⟨(himg b a ha).1, (himg b a ha).2.1⟩
    · rw [h.mem]
      exact (himg b a (Q812W2.img_frozen ha)).2.2 (fun hs => heapStatic_not_frozen hs ha)


end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- `QA` at the return of a path that wrote the frame and the bytes `HW`, with no system call. -/
theorem finNS4 (c : AC env p s) {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {A : BitVec 64} (HW : BitVec 64 → Prop) (st' : MallocngState)
    (hT : ∀ b, SV (s b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (s b).os)
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → r b j = (s b).regs.read j)
    (hr0 : ∀ b, r b 0#5 = A)
    (hwr : ∀ b, Q772.Wrote (fun a => Win (s false).sp 0x50 a ∨ HW a) (s b).mem (M b))
    (hHWrw : ∀ b a, HW a → IsRw (s b).mem a)
    (hHWimg : ∀ a, HW a → InImage a → HeapStatic a)
    (hHWfp : ∀ a, HW a → (InMRegion p.st p.rs a ∧ ¬ InLive p.L a ∧ ¬ InFlight p.fl a) ∨
      HeapStatic a)
    (hML : ∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a →
      (M false).read8 a = (M true).read8 a)
    (hS : AllocMetaSame p.st st')
    (hreg : ∀ a, InMRegion st' p.rs a ↔ InMRegion p.st p.rs a)
    (hlen : st'.metaAreas.length = p.st.metaAreas.length)
    (hphys : mPhys st' = mPhys p.st) (hinit : st'.initDone = 1)
    (haa : st'.availMetaAreas = p.st.availMetaAreas)
    (hab : st'.availMetaAreaBrk = p.st.availMetaAreaBrk)
    (hbody : ∀ b, StateInv st' ∧ MBody env p.L st' p.rs (p.fl ++ [A]) (T b))
    (hz : ∀ b, U64At (M b) A 0#64 ∧ U64At (M b) (A + 8#64) 0#64)
    (hsh : st'.metaAllocShift = p.st.metaAllocShift) :
    QA4 env p s T := by
  have hWimg : ∀ a, Win (s false).sp 0x50 a → ¬ InImage a := fun a h =>
    ((c.stk_q837l false).2.2 a (c.win false h)).2
  have hpv : ∀ b a, (T b).mem.perm a = (s b).mem.perm a ∧ (T b).mem.vmMeta a = (s b).mem.vmMeta a :=
    fun b a => by rw [(hT b).mem]; exact ⟨(hwr b).perm a, (hwr b).vm a⟩
  refine finalA4 c ⟨st', p.rs, 0, 0⟩ hT hr ((hr0 false).trans (hr0 true).symm)
    (fun b a ha => ⟨(hwr b).perm a, (hwr b).vm a, fun hs => (hwr b).rd a (by
      rintro (h | h)
      · exact hWimg a h ha
      · exact hs (hHWimg a h ha))⟩)
    (fun b a ha hn q hq => ?_) (fun a => ?_) (fun a => ?_) hML c.os_q837l (fun b => ?_) (fun _ => ⟨rfl, hsh⟩)
  · by_cases hw : Win (s false).sp 0x50 a ∨ HW a
    · rcases hw with h | h
      · exact rw_frozen (c.winRw b h) hq
      · exact rw_frozen (hHWrw b a h) hq
    · exact absurd ⟨(hwr b).perm a, (hwr b).vm a, (hwr b).rd a hw⟩ hn
  · rw [(hwr false).perm, (hwr true).perm]; exact c.low.2.2.2.2.1 a
  · rw [(hwr false).vm, (hwr true).vm]; exact c.low.2.2.2.2.2.1 a
  -- the postcondition
  have h := hT b
  have hx0 : (T b).regs.read 0 = A := (h.regs 0).trans (hr0 b)
  obtain ⟨hsi', hb'⟩ := hbody b
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hS
  have hsome : ∀ a, ((T b).mem.perm a).isSome = true → ((s b).mem.perm a).isSome = true :=
    fun a ha => by rw [(hpv b a).1] at ha; exact ha
  have hMG : MapGrowth (s b).mem (T b).mem (if metaShort p.st 1 then 1 else 0) p.B :=
    ⟨[], Nat.zero_le _, fun iv hiv => (by simp at hiv), fun a ha => Or.inl (hsome a ha)⟩
  have hGrow : MGrow p.st st' p.rs p.rs (p.fl ++ [(T b).regs.read 0]) (s b) (T b) := by
    refine ⟨?_, fun a ha => Or.inl (hsome a ha), fun a ha => (hreg a).2 ha, ?_, ?_, ?_, hinit, e9⟩
    · show (T b).os.physMemAvail + mPhys st' = (s b).os.physMemAvail + mPhys p.st
      rw [h.os, hphys]
    · rw [hlen]; exact Nat.le_refl _
    · rw [hlen]; exact Nat.le_succ _
    · rw [hlen]; intro hl; exact absurd hl (Nat.lt_irrefl _)
  refine ⟨⟨⟨h.status, h.pc, h.sp, fun i h1 h2 => (h.regs i).trans (hr b i h1), fun i _ _ => by
      rw [h.vregs]⟩, fun a ha => ?_, fun a _ => hpv b a, by rw [h.os], by rw [h.os], by rw [h.os],
      by rw [h.os], by rw [h.os], by rw [h.os], by rw [h.os]⟩,
    hsi', Q812X4.availNotLazy_pure (Q812X4.availNotLazy_pv (c.anl b) (hpv b)) haa hab,
    by rw [hx0]; exact hb', hGrow, hMG,
    ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩, by rw [hx0, h.mem]; exact (hz b).1,
    by rw [hx0, h.mem]; exact (hz b).2, fun a ha => Or.inl ((hreg a).1 ha)⟩
  · refine ⟨(hpv b a).1, (hpv b a).2, ?_⟩
    rw [h.mem]
    refine (hwr b).rd a ?_
    rintro (hw | hw)
    · exact ha (Or.inr (Or.inr (Or.inr (Or.inl (c.win b hw)))))
    · rcases hHWfp a hw with h1 | h1
      · exact ha (Or.inl h1)
      · exact ha (Or.inr (Or.inl h1))


/-- `QA` at the return of the pop of `h` off the free ring `h :: t`. -/
theorem popFin4 (c : AC env p s) {h : BitVec 64} {t : List (BitVec 64)}
    (hring : p.st.freeMetaRing = h :: t) (hinit : p.st.initDone = 1)
    {T : Bool → State} {M : Bool → Memory} {r : Bool → BitVec 5 → BitVec 64}
    (hT : ∀ b, SV (s b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (s b).os)
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → r b j = (s b).regs.read j)
    (hr0 : ∀ b, r b 0#5 = h)
    (hwr : ∀ b, Q772.Wrote (fun a => Win (s false).sp 0x50 a ∨ PopW h t a) (s b).mem (M b))
    (hML : ML (mSecOut p (fun i => i = 0#5) (s false)).mem (M false) (M true))
    (hc : ∀ b, U64At (M b) (mallocCtxAddr + 0x10#64) (t.headD 0#64))
    (hz0 : ∀ b, U64At (M b) h 0#64) (hz8 : ∀ b, U64At (M b) (h + 8#64) 0#64)
    (hn : ∀ b, t ≠ [] → U64At (M b) (t.getD 0 0#64) (t.getD (t.length - 1) 0#64) ∧
      U64At (M b) (t.getD (t.length - 1) 0#64 + 8#64) (t.getD 0 0#64)) :
    QA4 env p s T := by
  have hsi := c.si_q837l
  have memR : ∀ x, x = h ∨ x ∈ t → x ∈ p.st.freeMetaRing := fun x hx => by
    rw [hring]
    rcases hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hx
  have rslot : ∀ x, x = h ∨ x ∈ t → SlotAt p.st x := fun x hx => ring_slot hsi (memR x hx)
  have hsh := rslot h (Or.inl rfl)
  -- the written bytes
  have sw : ∀ a, PopW h t a → CtxMut a ∨ ∃ x, (x = h ∨ x ∈ t) ∧ InRange x 40 a := by
    intro a ha
    rcases ha with ha | ha | ⟨ht, ha⟩ | ⟨ht, ha⟩
    · exact Or.inl (ctx16_mut (o := 0x10) (by omega) ha)
    · exact Or.inr ⟨h, Or.inl rfl, slot_word hsi hsh (o := 0) (n := 16) (by omega)
        (by rw [← add0]; exact ha)⟩
    · have hm := getD_mem (t := t) (i := 0) (len_pos ht)
      exact Or.inr ⟨_, Or.inr hm, slot_word hsi (rslot _ (Or.inr hm)) (o := 0) (n := 8) (by omega)
        (by rw [← add0]; exact ha)⟩
    · have hm := getD_mem (t := t) (i := t.length - 1) (by have := len_pos ht; omega)
      exact Or.inr ⟨_, Or.inr hm, slot_word hsi (rslot _ (Or.inr hm)) (o := 8) (n := 8) (by omega) ha⟩
  have sb : ∀ b x, (x = h ∨ x ∈ t) → ∀ a, InRange x 40 a →
      IsRw (s b).mem a ∧ ¬ InImage a ∧ ¬ env.others a ∧
        (InMRegion p.st p.rs a ∧ ¬ InLive p.L a ∧ ¬ InFlight p.fl a) := fun b x hx a ha =>
    slotByte c (rslot x hx) (ring_notFl c (memR x hx)) ha b
  have hpv : ∀ b a, (T b).mem.perm a = (s b).mem.perm a ∧ (T b).mem.vmMeta a = (s b).mem.vmMeta a :=
    fun b a => by rw [(hT b).mem]; exact ⟨(hwr b).perm a, (hwr b).vm a⟩
  refine finNS4 c (PopW h t) { p.st with freeMetaRing := t } hT hr hr0 hwr
    (fun b a ha => ?_) (fun a ha hi => ?_) (fun a ha => ?_) hML
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun a => Iff.rfl) rfl rfl hinit rfl rfl
    (fun b => ?_) (fun b => ⟨hz0 b, hz8 b⟩) rfl
  · rcases sw a ha with h1 | ⟨x, hx, hxa⟩
    · exact ctx_rw_q837l (c.mb_q837l b).1.1 (ctxMut_static h1)
    · exact (sb b x hx a hxa).1
  · rcases sw a ha with h1 | ⟨x, hx, hxa⟩
    · exact ctxMut_static h1
    · exact absurd hi (sb false x hx a hxa).2.1
  · rcases sw a ha with h1 | ⟨x, hx, hxa⟩
    · exact Or.inr (ctxMut_static h1)
    · exact Or.inl (sb false x hx a hxa).2.2.2
  · refine popBody hsi (c.mb_q837l b) hring (hT b).os (hpv b) (fun a h1 h2 => ?_) (by rw [(hT b).mem]; exact hc b)
      (by rw [(hT b).mem]; exact hz0 b) (by rw [(hT b).mem]; exact hz8 b)
      (fun ht => by rw [(hT b).mem]; exact hn b ht)
    rw [(hT b).mem]
    refine (hwr b).rd a ?_
    rintro (hw | hw)
    · exact h2 (c.winOth b hw)
    · exact h1 hw


/-- A return that meets `QA` ends the run. -/
theorem doneA4 {k : State → State} {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState}
    (hT : ∀ b, SV (s b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (O b))
    (hq : QA4 env p s T) : TR k s T (QA4 env p s) :=
  Arm64Ct.treach_done (fun b => Or.inl (Or.inl ⟨(hT b).status, (hT b).pc, (hT b).sp⟩)) hq


end

end Q812AM4
end

section
-- module Solutions.Q837L.Q812.AllocMetaV4_B
/-!
# q812 `__malloc_alloc_meta`, v4: the free-ring pops for `QA4`

Copies of `popOne` and `popMany` ending in `popFin4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM4

open Q812AM3
open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sBc sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The pop of the only entry `h`. -/
theorem popOne4 {k : State → State} (c : AC env p s) {h : BitVec 64}
    (hring : p.st.freeMetaRing = [h]) (hinit : p.st.initDone = 1) {S : Bool → State}
    (hS : ∀ b, SV (s b) (S b) 0x100bb48#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (fR (s b) (fB (s false).sp) 1#64) none (s b).os) :
    TR k s S (QA4 env p s) := by
  have hsi := c.si_q837l
  have hlt := c.hlt_q837l
  have hal := c.hal_q837l
  have hsep := (c.mb_q837l false).2.1
  have habs := (c.mb_q837l false).2.2.1
  have hmem : h ∈ p.st.freeMetaRing := by rw [hring]; exact List.mem_cons_self
  have hsh := ring_slot hsi hmem
  have hfh := ring_notFl c hmem
  have hof := slot_ne0 hsi hsh
  refine popPre c hring hS (fun T hT => ?_)
  refine sBc hT hlt 0xab5c .EQ 0xac#64 0x100bc08#64 rfl
    (by rw [Q812C.c_eq64]; simp [ringNext_single]) (fun T hT' => ?_)
  clear hT
  have rC : ∀ b, Q772.RwN (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x10#64) 8 := fun b =>
    (fM_wrote_q837l c b).rwN (ctxRw c b (c0 := 0x10) (by omega))
  refine sSt_q837l hT' hlt 0xac08 .X64 .xzr (.Offset (.gpr 1#5) 0x10#64) (mallocCtxAddr + 0x10#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hT' b).regs, mallocCtxAddr]) rC (fun b => by simp)
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT' b).code (rC b))
    (fun T hT => ?_)
  clear hT'
  refine stJ_q837l hT hlt 0xac0c (.b 0x198#64) 0x100bda4#64 rfl (fun b => by simp [(hT b).pc])
    (fun T hT' => ?_)
  clear hT
  -- the memory
  obtain ⟨M1, hM1⟩ : ∃ M1 : Bool → Memory, M1 = fun b =>
      (fM (s b) (fB (s false).sp)).write64 (mallocCtxAddr + 0x10#64) 0#64 := ⟨_, rfl⟩
  have hV : ∀ b, SV (s b) (T b) 0x100bda4#64 (fB (s false).sp) (M1 b) _ _ (s b).os := fun b =>
    (hT' b).cast_q837l rfl rfl (by rw [hM1]; rfl) (fun _ => rfl)
  clear hT'
  have rH : ∀ b, Q772.RwN (fM (s b) (fB (s false).sp)) h 8 := fun b =>
    (fM_wrote_q837l c b).rwN (slotRw0 c hsh hfh b)
  have rH8 : ∀ b, Q772.RwN (fM (s b) (fB (s false).sp)) (h + 8#64) 8 := fun b =>
    (fM_wrote_q837l c b).rwN (slotRw c hsh hfh (o := 8) (by omega) b)
  have hwH : ∀ b, Q772.Wrote (PopW h [] ) (fM (s b) (fB (s false).sp))
      (((M1 b).write64 h 0#64).write64 (h + 8#64) 0#64) := fun b => by
    rw [hM1]
    have w1 := Q772.Wrote.w64_q837l (A := PopW h []) (m := fM (s b) (fB (s false).sp)) 0#64
      (a := mallocCtxAddr + 0x10#64) (fun i hi => Or.inl (inRange_add_q837l (ctx_of8 (by omega)) hi))
      (rC b)
    have w2 := w1.trans_q837l (Q772.Wrote.w64_q837l (a := h) 0#64
      (fun i hi => Or.inr (Or.inl (inRange_add_q837l (by omega) (by omega)))) (w1.rwN (rH b)))
    have w3 := w2.trans_q837l (Q772.Wrote.w64_q837l (a := h + 8#64) 0#64
      (fun i hi => Or.inr (Or.inl (in16 (by omega) hi))) (w2.rwN (rH8 b)))
    exact w3
  have hfr := fun b => frameRd c b (hwH b) (popW_oth c hring)
  have rM1 : ∀ b, Q772.RwN (M1 b) h 8 ∧ Q772.RwN (M1 b) (h + 8#64) 8 ∧
      (∀ o, o + 8 ≤ 0x50 → Q772.RwN (M1 b) (fB (s false).sp + BitVec.ofNat 64 o) 8) ∧
      U64At (M1 b) (mallocCtxAddr + 0x10#64) 0#64 := fun b => by
    rw [hM1]
    exact ⟨Q772.rwN_write64_q837l _ _ (rH b), Q772.rwN_write64_q837l _ _ (rH8 b),
      fun o ho => Q772.rwN_write64_q837l _ _ (fM_rwN_q837l c b o ho), u64_w64_q837l (rC b)⟩
  refine retRun hV (fB_ret _) hlt (fun b => c.sp b) hal (fun b => c.ra_ne b _ (by decide) (by decide))
    (A := h) (Y := (s false).regs.read 30) (fun b => by simp)
    (fun b => (rM1 b).1) (fun b => (rM1 b).2.1) (fun b => (rM1 b).2.2.1)
    (fun b => (hfr b).2.1.trans (c.x30 b)) (fun T hT => ?_)
  clear hV
  have hT' := fun b => (hT b).cast_q837l (c.x30 b).symm (c.sp b).symm rfl (fun _ => rfl)
  refine doneA4 hT' ?_
  refine popFin4 c hring hinit hT' (fun b j hj => ?_) (fun b => by simp)
    (fun b => ((fM_wrote_q837l c b).mono_q837l (fun a h => Or.inl h)).trans_q837l ((hwH b).mono_q837l (fun a h => Or.inr h)))
    (by rw [hM1]; exact Q812AM3.ML.w64 (Q812AM3.ML.w64 (Q812AM3.ML.w64 (fM_ML c) _ _) _ _) _ _)
    (fun b => ?_) (fun b => ?_)
    (fun b => ?_)
    (fun b ht => absurd rfl ht)
  · refine retRegs (x := fun j => (s b).regs.read j) h _ _ _ _ (hfr b).2.2.1 (hfr b).2.2.2 (hfr b).1
      (c.x30 b).symm
      (fun j h1 h2 h3 => ?_) j hj
    exact pop_hi (s b) _ h _ _ (fun j _ => rfl) j h1 h2 h3
  · exact u64_wa _ (Q772.rwN_write64_q837l _ _ (rM1 b).2.1) (slot_of hsi hsh (o := 8) (by omega))
      (cw_ap hsi hsep habs hsh (o2 := 8) (by omega) (c0 := 0x10) (by omega))
      (u64_wa _ (rM1 b).1 (by omega) (cw_ap0 hsi hsep habs hsh (c0 := 0x10) (by omega))
        (rM1 b).2.2.2)
  · exact u64_wa _ (Q772.rwN_write64_q837l _ _ (rM1 b).2.1) (slot_of hsi hsh (o := 8) (by omega))
      (sw_ap0 hsi hsh hsh (o2 := 8) (by omega) (Or.inr (Nat.le_refl _))) (u64_w64_q837l (rM1 b).1)
  · exact u64_w64_q837l (Q772.rwN_write64_q837l _ _ (rM1 b).2.1)


/-- The pop of the head `h` of a ring `h :: t` with `t ≠ []`. -/
theorem popMany4 {k : State → State} (c : AC env p s) {h : BitVec 64} {t : List (BitVec 64)}
    (hring : p.st.freeMetaRing = h :: t) (ht : t ≠ []) (hinit : p.st.initDone = 1)
    {S : Bool → State}
    (hS : ∀ b, SV (s b) (S b) 0x100bb48#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (fR (s b) (fB (s false).sp) 1#64) none (s b).os) :
    TR k s S (QA4 env p s) := by
  have hsi := c.si_q837l
  have hlt := c.hlt_q837l
  have hal := c.hal_q837l
  have hsep := (c.mb_q837l false).2.1
  have habs := (c.mb_q837l false).2.2.1
  have memR : ∀ x, x = h ∨ x ∈ t → x ∈ p.st.freeMetaRing := fun x hx => by
    rw [hring]
    rcases hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hx
  have hnd : (h :: t).Nodup := hring ▸ hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hht : h ∉ t := (List.nodup_cons.1 hnd).1
  have hnxm : rNx t ∈ t := getD_mem (len_pos ht)
  have hpvm : rPv t ∈ t := getD_mem (by have := len_pos ht; omega)
  have hhn : h ≠ rNx t := fun e => hht (e ▸ hnxm)
  have hhp : h ≠ rPv t := fun e => hht (e ▸ hpvm)
  have hsh := ring_slot hsi (memR h (Or.inl rfl))
  have hfh := ring_notFl c (memR h (Or.inl rfl))
  have hnS := ring_slot hsi (memR _ (Or.inr hnxm))
  have hfn := ring_notFl c (memR _ (Or.inr hnxm))
  have hpS := ring_slot hsi (memR _ (Or.inr hpvm))
  have hfp := ring_notFl c (memR _ (Or.inr hpvm))
  have eN : ringNext (h :: t) 0 = rNx t := ringNext_head h t ht
  have eP : ringPrev (h :: t) 0 = rPv t := ringPrev_head h t ht
  -- the words at the start
  have rC : ∀ b, Q772.RwN (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x10#64) 8 := fun b =>
    (fM_wrote_q837l c b).rwN (ctxRw c b (c0 := 0x10) (by omega))
  have rH : ∀ b, Q772.RwN (fM (s b) (fB (s false).sp)) h 8 := fun b =>
    (fM_wrote_q837l c b).rwN (slotRw0 c hsh hfh b)
  have rH8 : ∀ b, Q772.RwN (fM (s b) (fB (s false).sp)) (h + 8#64) 8 := fun b =>
    (fM_wrote_q837l c b).rwN (slotRw c hsh hfh (o := 8) (by omega) b)
  have rN : ∀ b, Q772.RwN (fM (s b) (fB (s false).sp)) (rNx t) 8 := fun b =>
    (fM_wrote_q837l c b).rwN (slotRw0 c hnS hfn b)
  have rP8 : ∀ b, Q772.RwN (fM (s b) (fB (s false).sp)) (rPv t + 8#64) 8 := fun b =>
    (fM_wrote_q837l c b).rwN (slotRw c hpS hfp (o := 8) (by omega) b)
  have hF : ∀ b, U64At (fM (s b) (fB (s false).sp)) h (rPv t) ∧
      U64At (fM (s b) (fB (s false).sp)) (h + 8#64) (rNx t) := fun b => by
    have := (c.mb_q837l b).1.2.2.1
    rw [hring] at this
    have h0 := this 0 (by simp)
    rw [← eN, ← eP]
    exact ⟨slotF0 c hsh hfh b h0.1, slotF c hsh hfh (o := 8) (by omega) b h0.2⟩
  have hCF : ∀ b, U64At (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x10#64) h := fun b => by
    have := (c.mb_q837l b).1.1.2.2.2.1
    rw [hring] at this
    exact ctxF_q837l c b (c0 := 0x10) (by omega) this
  refine popPre c hring hS (fun T hT => ?_)
  refine sBc hT hlt 0xab5c .EQ 0xac#64 0x100bb60#64 rfl
    (by rw [Q812C.c_eq64, eN]; simp [hhn]) (fun T hT' => ?_)
  clear hT
  refine sLd hT' hlt 0xab60 .W64 .X64 2 (.Offset (.gpr 19#5) 0#64) h (fun _ => rPv t) rfl
    (fun b => by simp [(hT' b).regs]) (fun b => (Q812C.u64_read (hF b).1).2)
    (fun b => by simp [(Q812C.u64_read (hF b).1).1]) (fun T hT => ?_)
  clear hT'
  refine sSt_q837l hT hlt 0xab64 .X64 (.gpr 0#5) (.Offset (.gpr 2#5) 8#64) (rPv t + 8#64)
    (fun _ => rNx t) rfl (fun b => by simp [(hT b).regs]) rP8 (fun b => by simp [(hT b).regs, eN])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT b).code (rP8 b))
    (fun T hT' => ?_)
  clear hT
  have hT2 : ∀ b, SV (s b) (T b) 0x100bb68#64 (fB (s false).sp)
      ((fM (s b) (fB (s false).sp)).write64 (rPv t + 8#64) (rNx t)) _ _ (s b).os := fun b =>
    (hT' b).cast_q837l rfl rfl (by simp only [Mem.writeSized]) (fun _ => rfl)
  clear hT'
  have hP2 : ∀ b, U64At ((fM (s b) (fB (s false).sp)).write64 (rPv t + 8#64) (rNx t)) h (rPv t) :=
    fun b => u64_wa _ (rP8 b) (slot_of hsi hpS (o := 8) (by omega))
      (sw_ap0 hsi hsh hpS (o2 := 8) (by omega) (Or.inl hhp)) (hF b).1
  refine sLd hT2 hlt 0xab68 .W64 .X64 2 (.Offset (.gpr 19#5) 0#64) h (fun _ => rPv t) rfl
    (fun b => by simp [(hT2 b).regs]) (fun b => (Q812C.u64_read (hP2 b)).2)
    (fun b => by simp [(Q812C.u64_read (hP2 b)).1]) (fun T hT => ?_)
  clear hT2
  have rN2 : ∀ b, Q772.RwN ((fM (s b) (fB (s false).sp)).write64 (rPv t + 8#64) (rNx t)) (rNx t) 8 :=
    fun b => Q772.rwN_write64_q837l _ _ (rN b)
  refine sSt_q837l hT hlt 0xab6c .X64 (.gpr 2#5) (.Offset (.gpr 0#5) 0#64) (rNx t)
    (fun _ => rPv t) rfl (fun b => by simp [(hT b).regs, eN]) rN2 (fun b => by simp [(hT b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT b).code (rN2 b))
    (fun T hT' => ?_)
  clear hT
  have hT3 : ∀ b, SV (s b) (T b) 0x100bb70#64 (fB (s false).sp)
      (((fM (s b) (fB (s false).sp)).write64 (rPv t + 8#64) (rNx t)).write64 (rNx t) (rPv t)) _ _
      (s b).os := fun b =>
    (hT' b).cast_q837l rfl rfl (by simp only [Mem.writeSized]) (fun _ => rfl)
  clear hT'
  have hC3 : ∀ b, U64At (((fM (s b) (fB (s false).sp)).write64 (rPv t + 8#64) (rNx t)).write64
      (rNx t) (rPv t)) (mallocCtxAddr + 0x10#64) h := fun b =>
    u64_wa _ (rN2 b) (slot_of0 hsi hnS) (cw_ap0 hsi hsep habs hnS (c0 := 0x10) (by omega))
      (u64_wa _ (rP8 b) (slot_of hsi hpS (o := 8) (by omega))
        (cw_ap hsi hsep habs hpS (o2 := 8) (by omega) (c0 := 0x10) (by omega)) (hCF b))
  refine sLd hT3 hlt 0xab70 .W64 .X64 0 (.Offset (.gpr 1#5) 0x10#64) (mallocCtxAddr + 0x10#64)
    (fun _ => h) rfl (fun b => by simp [(hT3 b).regs, mallocCtxAddr])
    (fun b => (Q812C.u64_read (hC3 b)).2) (fun b => by simp [(Q812C.u64_read (hC3 b)).1])
    (fun T hT => ?_)
  refine stF hT hlt 0xab74 (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 0#5) .LSL 0)
    0x100bb78#64 (fun _ => fsub64 h h) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub64]) (fun T hT' => ?_)
  clear hT
  refine sBc hT' hlt 0xab78 .NE 0x22c#64 0x100bb7c#64 rfl (by rw [Q812C.c_ne64]; simp)
    (fun T hT => ?_)
  clear hT'
  have hN3 : ∀ b, U64At (((fM (s b) (fB (s false).sp)).write64 (rPv t + 8#64) (rNx t)).write64
      (rNx t) (rPv t)) (h + 8#64) (rNx t) := fun b =>
    u64_wa _ (rN2 b) (slot_of0 hsi hnS) (sw_ap0' hsi hsh hnS (o1 := 8) (by omega) (Or.inl hhn))
      (u64_wa _ (rP8 b) (slot_of hsi hpS (o := 8) (by omega))
        (sw_ap hsi hsh hpS (o1 := 8) (o2 := 8) (by omega) (by omega) (Or.inl hhp)) (hF b).2)
  refine sLd hT hlt 0xab7c .W64 .X64 0 (.Offset (.gpr 19#5) 8#64) (h + 8#64)
    (fun _ => rNx t) rfl (fun b => by simp [(hT b).regs])
    (fun b => (Q812C.u64_read (hN3 b)).2) (fun b => by simp [(Q812C.u64_read (hN3 b)).1])
    (fun T hT' => ?_)
  clear hT
  have rC3 : ∀ b, Q772.RwN (((fM (s b) (fB (s false).sp)).write64 (rPv t + 8#64) (rNx t)).write64
      (rNx t) (rPv t)) (mallocCtxAddr + 0x10#64) 8 := fun b =>
    Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rC b))
  refine sSt_q837l hT' hlt 0xab80 .X64 (.gpr 0#5) (.Offset (.gpr 1#5) 0x10#64) (mallocCtxAddr + 0x10#64)
    (fun _ => rNx t) rfl (fun b => by simp [(hT' b).regs, mallocCtxAddr]) rC3
    (fun b => by simp [(hT' b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT' b).code (rC3 b))
    (fun T hT => ?_)
  clear hT'
  refine stJ_q837l hT hlt 0xab84 (.b 0x220#64) 0x100bda4#64 rfl (fun b => by simp [(hT b).pc])
    (fun T hT' => ?_)
  clear hT
  -- the memory before the return
  have rM : ∀ b, Q772.RwN (popMem (fM (s b) (fB (s false).sp)) h t) h 8 ∧
      Q772.RwN (popMem (fM (s b) (fB (s false).sp)) h t) (h + 8#64) 8 ∧
      (∀ o, o + 8 ≤ 0x50 →
        Q772.RwN (popMem (fM (s b) (fB (s false).sp)) h t) (fB (s false).sp + BitVec.ofNat 64 o) 8) ∧
      U64At (popMem (fM (s b) (fB (s false).sp)) h t) (mallocCtxAddr + 0x10#64) (rNx t) ∧
      U64At (popMem (fM (s b) (fB (s false).sp)) h t) (rNx t) (rPv t) ∧
      U64At (popMem (fM (s b) (fB (s false).sp)) h t) (rPv t + 8#64) (rNx t) := fun b => by
    unfold popMem
    refine ⟨Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rH b))),
      Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rH8 b))),
      fun o ho => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _
        (fM_rwN_q837l c b o ho))), u64_w64_q837l (rC3 b), ?_, ?_⟩
    · exact u64_wa _ (rC3 b) (ctx_of8 (by omega)) (sc_ap0 hsi hsep habs hnS (c0 := 0x10) (by omega))
        (u64_w64_q837l (rN2 b))
    · exact u64_wa _ (rC3 b) (ctx_of8 (by omega))
        (sc_ap hsi hsep habs hpS (o1 := 8) (by omega) (c0 := 0x10) (by omega))
        (u64_wa _ (rN2 b) (slot_of0 hsi hnS)
          (sw_ap0' hsi hpS hnS (o1 := 8) (by omega) (Or.inr (Nat.le_refl _))) (u64_w64_q837l (rP8 b)))
  have hV : ∀ b, SV (s b) (T b) 0x100bda4#64 (fB (s false).sp)
      (popMem (fM (s b) (fB (s false).sp)) h t) _ _ (s b).os := fun b =>
    (hT' b).cast_q837l rfl rfl (by unfold popMem; simp only [Mem.writeSized]) (fun _ => rfl)
  clear hT'
  have hwH : ∀ b, Q772.Wrote (PopW h t) (fM (s b) (fB (s false).sp))
      (((popMem (fM (s b) (fB (s false).sp)) h t).write64 h 0#64).write64 (h + 8#64) 0#64) :=
    fun b => by
    have hof := slot_ne0 hsi hsh
    have w1 := Q772.Wrote.w64_q837l (A := PopW h t) (m := fM (s b) (fB (s false).sp)) (rNx t)
      (a := rPv t + 8#64)
      (fun i hi => Or.inr (Or.inr (Or.inr ⟨ht, inRange_add_q837l (slot_of hsi hpS (o := 8) (by omega)) hi⟩)))
      (rP8 b)
    have w2 := w1.trans_q837l (Q772.Wrote.w64_q837l (a := rNx t) (rPv t)
      (fun i hi => Or.inr (Or.inr (Or.inl ⟨ht, inRange_add_q837l (slot_of0 hsi hnS) hi⟩)))
      (w1.rwN (rN b)))
    have w3 := w2.trans_q837l (Q772.Wrote.w64_q837l (a := mallocCtxAddr + 0x10#64) (rNx t)
      (fun i hi => Or.inl (inRange_add_q837l (ctx_of8 (by omega)) hi)) (w2.rwN (rC b)))
    have w4 := w3.trans_q837l (Q772.Wrote.w64_q837l (a := h) 0#64
      (fun i hi => Or.inr (Or.inl (inRange_add_q837l (by omega) (by omega)))) (w3.rwN (rH b)))
    have w5 := w4.trans_q837l (Q772.Wrote.w64_q837l (a := h + 8#64) 0#64
      (fun i hi => Or.inr (Or.inl (in16 (by omega) hi))) (w4.rwN (rH8 b)))
    exact w5
  have hfr := fun b => frameRd c b (hwH b) (popW_oth c hring)
  refine retRun hV (fB_ret _) hlt (fun b => c.sp b) hal (fun b => c.ra_ne b _ (by decide) (by decide))
    (A := h) (Y := (s false).regs.read 30) (fun b => by simp)
    (fun b => (rM b).1) (fun b => (rM b).2.1) (fun b => (rM b).2.2.1)
    (fun b => (hfr b).2.1.trans (c.x30 b)) (fun T hT => ?_)
  clear hV
  have hT' := fun b => (hT b).cast_q837l (c.x30 b).symm (c.sp b).symm rfl (fun _ => rfl)
  refine doneA4 hT' ?_
  refine popFin4 c hring hinit hT' (fun b j hj => ?_) (fun b => by simp)
    (fun b => ((fM_wrote_q837l c b).mono_q837l (fun a h => Or.inl h)).trans_q837l ((hwH b).mono_q837l (fun a h => Or.inr h)))
    (by
      unfold popMem
      exact Q812AM3.ML.w64 (Q812AM3.ML.w64 (Q812AM3.ML.w64 (Q812AM3.ML.w64 (Q812AM3.ML.w64
        (fM_ML c) _ _) _ _) _ _) _ _) _ _)
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b _ => ⟨?_, ?_⟩)
  · refine retRegs (x := fun j => (s b).regs.read j) h _ _ _ _ (hfr b).2.2.1 (hfr b).2.2.2 (hfr b).1
      (c.x30 b).symm (fun j h1 h2 h3 => ?_) j hj
    simp (disch := first | decide | assumption) only [uhi_q837l]
    exact fR_hi_q837l _ _ _ j h1 h2 h3
  · rw [headD_nx ht]
    exact u64_wa _ (Q772.rwN_write64_q837l _ _ (rM b).2.1) (slot_of hsi hsh (o := 8) (by omega))
      (cw_ap hsi hsep habs hsh (o2 := 8) (by omega) (c0 := 0x10) (by omega))
      (u64_wa _ (rM b).1 (slot_of0 hsi hsh) (cw_ap0 hsi hsep habs hsh (c0 := 0x10) (by omega))
        (rM b).2.2.2.1)
  · exact u64_wa _ (Q772.rwN_write64_q837l _ _ (rM b).2.1) (slot_of hsi hsh (o := 8) (by omega))
      (sw_ap0 hsi hsh hsh (o2 := 8) (by omega) (Or.inr (Nat.le_refl _))) (u64_w64_q837l (rM b).1)
  · exact u64_w64_q837l (Q772.rwN_write64_q837l _ _ (rM b).2.1)
  · exact u64_wa _ (Q772.rwN_write64_q837l _ _ (rM b).2.1) (slot_of hsi hsh (o := 8) (by omega))
      (sw_ap0 hsi hnS hsh (o2 := 8) (by omega) (Or.inl (Ne.symm hhn)))
      (u64_wa _ (rM b).1 (slot_of0 hsi hsh) (sw_ap00 hsi hnS hsh (Ne.symm hhn)) (rM b).2.2.2.2.1)
  · exact u64_wa _ (Q772.rwN_write64_q837l _ _ (rM b).2.1) (slot_of hsi hsh (o := 8) (by omega))
      (sw_ap hsi hpS hsh (o1 := 8) (o2 := 8) (by omega) (by omega) (Or.inl (Ne.symm hhp)))
      (u64_wa _ (rM b).1 (slot_of0 hsi hsh)
        (sw_ap0' hsi hpS hsh (o1 := 8) (by omega) (Or.inl (Ne.symm hhp))) (rM b).2.2.2.2.2)


end

end Q812AM4
end

section
-- module Solutions.Q837L.Q812.AllocMetaV4_C
/-!
# q812 `__malloc_alloc_meta`, v4: the carve for `QA4`

Copies of `carveFin` and `carveRun` for `QA4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM4

open Q812AM3
open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sBc sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- `QA` at the return of the carve of `avail_meta`. -/
theorem carveFin4 (c : AC env p s) (hring : p.st.freeMetaRing = []) (hc : 0 < p.st.availMetaCount)
    (hinit : p.st.initDone = 1)
    {T : Bool → State} {M : Bool → Memory} {r : Bool → BitVec 5 → BitVec 64}
    (hT : ∀ b, SV (s b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (s b).os)
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → r b j = (s b).regs.read j)
    (hr0 : ∀ b, r b 0#5 = p.st.availMeta)
    (hwr : ∀ b, Q772.Wrote (fun a => Win (s false).sp 0x50 a ∨ CarveW p.st.availMeta a)
      (s b).mem (M b))
    (hML : ML (mSecOut p (fun i => i = 0#5) (s false)).mem (M false) (M true))
    (f18 : ∀ b, U64At (M b) (mallocCtxAddr + 0x18#64) (p.st.availMeta + BitVec.ofNat 64 40))
    (f20 : ∀ b, U64At (M b) (mallocCtxAddr + 0x20#64) (BitVec.ofNat 64 (p.st.availMetaCount - 1)))
    (hz0 : ∀ b, U64At (M b) p.st.availMeta 0#64)
    (hz8 : ∀ b, U64At (M b) (p.st.availMeta + 8#64) 0#64) :
    QA4 env p s T := by
  have hsi := c.si_q837l
  obtain ⟨ma0, A⟩ := amNat hsi hc
  have hamS := am_slotAt A hc
  have hfl : ∀ f ∈ p.fl, f ≠ p.st.availMeta := fun f hf =>
    am_ne_slotOf hsi A ((c.mb_q837l false).2.2.2.2.2.2.2.2.2.2.1.2 f hf).1
  have sw : ∀ a, CarveW p.st.availMeta a → CtxMut a ∨ InRange p.st.availMeta 40 a := by
    intro a ha
    rcases ha with ha | ha
    · left; left
      unfold InRange at ha ⊢
      have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
      have e2 : (mallocCtxAddr + 0x18#64).toNat = 0x1011218 + 0x18 := by
        rw [toNat_add_ofNat_q837l _ _ (by rw [e]; omega), e]
      rw [e2] at ha; rw [e]; omega
    · right
      exact slot_word hsi hamS (o := 0) (n := 16) (by omega) (by rw [← add0]; exact ha)
  have hpv : ∀ b a, (T b).mem.perm a = (s b).mem.perm a ∧ (T b).mem.vmMeta a = (s b).mem.vmMeta a :=
    fun b a => by rw [(hT b).mem]; exact ⟨(hwr b).perm a, (hwr b).vm a⟩
  refine finNS4 c (CarveW p.st.availMeta) (carveSt p.st) hT hr hr0 hwr
    (fun b a ha => ?_) (fun a ha hi => ?_) (fun a ha => ?_) hML
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun a => inMRegion_carve)
    (by rw [cs_ma, List.length_map]) (by unfold mPhys; rw [cs_ma, List.length_map]; rfl) hinit rfl rfl
    (fun b => ?_) (fun b => ⟨hz0 b, hz8 b⟩) rfl
  · rcases sw a ha with h1 | h1
    · exact ctx_rw_q837l (c.mb_q837l b).1.1 (ctxMut_static h1)
    · exact (slotByte c hamS hfl h1 b).1
  · rcases sw a ha with h1 | h1
    · exact ctxMut_static h1
    · exact absurd hi (slotByte c hamS hfl h1 false).2.1
  · rcases sw a ha with h1 | h1
    · exact Or.inr (ctxMut_static h1)
    · exact Or.inl (slotByte c hamS hfl h1 false).2.2.2
  · refine carveBody hsi (c.mb_q837l b) hring hc (hT b).os (hpv b) (fun a h1 h2 => ?_)
      (by rw [(hT b).mem]; exact f18 b) (by rw [(hT b).mem]; exact f20 b)
    rw [(hT b).mem]
    refine (hwr b).rd a ?_
    rintro (hw | hw)
    · exact h2 (c.winOth b hw)
    · exact h1 hw


/-- The carve of the slot at `avail_meta`. -/
theorem carveRun4 {k : State → State} (c : AC env p s) (hring : p.st.freeMetaRing = [])
    (hc : 0 < p.st.availMetaCount) (hinit : p.st.initDone = 1) {S : Bool → State}
    (hS : ∀ b, SV (s b) (S b) 0x100bd90#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os) :
    TR k s S (QA4 env p s) := by
  have hsi := c.si_q837l
  have hlt := c.hlt_q837l
  have hal := c.hal_q837l
  have hsep := (c.mb_q837l false).2.1
  have habs := (c.mb_q837l false).2.2.1
  obtain ⟨ma0, A⟩ := amNat hsi hc
  have hamS := am_slotAt A hc
  have hfl : ∀ f ∈ p.fl, f ≠ p.st.availMeta := fun f hf =>
    am_ne_slotOf hsi A ((c.mb_q837l false).2.2.2.2.2.2.2.2.2.2.1.2 f hf).1
  have hof := slot_ne0 hsi hamS
  have hAm : ∀ b, U64At (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x18#64) p.st.availMeta :=
    fun b => ctxF_q837l c b (c0 := 0x18) (by omega) (c.mb_q837l b).1.1.2.2.2.2.1
  refine sLd hS hlt 0xad90 .W64 .X64 19 (.Offset (.gpr 1#5) 0x18#64) (mallocCtxAddr + 0x18#64)
    (fun _ => p.st.availMeta) rfl (fun b => by simp [(hS b).regs, mallocCtxAddr])
    (fun b => (Q812C.u64_read (hAm b)).2) (fun b => by simp [(Q812C.u64_read (hAm b)).1])
    (fun T hT => ?_)
  refine stR_q837l hT hlt 0xad94 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false)
    0x100bd98#64 0 (fun _ => BitVec.ofNat 64 (p.st.availMetaCount - 1)) rfl
    (fun b => by
      rw [x_subi _ _ _ _ rfl rfl, (hT b).regs, (hT b).pc, ← ofNat_sub1 _ hc (cnt_lt c)]; simp)
    (fun T hT' => ?_)
  clear hT
  have rC18 : ∀ b, Q772.RwN (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x18#64) 8 := fun b =>
    (fM_wrote_q837l c b).rwN (ctxRw c b (c0 := 0x18) (by omega))
  have rC20 : ∀ b, Q772.RwN (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x20#64) 8 := fun b =>
    (fM_wrote_q837l c b).rwN (ctxRw c b (c0 := 0x20) (by omega))
  refine tailRun hT' hlt (A := p.st.availMeta) (C := BitVec.ofNat 64 (p.st.availMetaCount - 1))
    (fun b => by simp) (fun b => by simp) (fun b => by simp [fR]) rC18 rC20
    (fun T hT => ?_)
  clear hT'
  have rH : ∀ b, Q772.RwN (fM (s b) (fB (s false).sp)) p.st.availMeta 8 := fun b =>
    (fM_wrote_q837l c b).rwN (slotRw0 c hamS hfl b)
  have rH8 : ∀ b, Q772.RwN (fM (s b) (fB (s false).sp)) (p.st.availMeta + 8#64) 8 := fun b =>
    (fM_wrote_q837l c b).rwN (slotRw c hamS hfl (o := 8) (by omega) b)
  obtain ⟨M1, hM1⟩ : ∃ M1 : Bool → Memory, M1 = fun b =>
      ((fM (s b) (fB (s false).sp)).write64 (mallocCtxAddr + 0x18#64)
        (p.st.availMeta + 40#64)).write64 (mallocCtxAddr + 0x20#64)
        (BitVec.ofNat 64 (p.st.availMetaCount - 1)) := ⟨_, rfl⟩
  have hV : ∀ b, SV (s b) (T b) 0x100bda4#64 (fB (s false).sp) (M1 b) _ _ (s b).os := fun b =>
    (hT b).cast_q837l rfl rfl (by rw [hM1]) (fun _ => rfl)
  clear hT
  have rM1 : ∀ b, Q772.RwN (M1 b) p.st.availMeta 8 ∧ Q772.RwN (M1 b) (p.st.availMeta + 8#64) 8 ∧
      (∀ o, o + 8 ≤ 0x50 → Q772.RwN (M1 b) (fB (s false).sp + BitVec.ofNat 64 o) 8) ∧
      U64At (M1 b) (mallocCtxAddr + 0x18#64) (p.st.availMeta + BitVec.ofNat 64 40) ∧
      U64At (M1 b) (mallocCtxAddr + 0x20#64) (BitVec.ofNat 64 (p.st.availMetaCount - 1)) :=
    fun b => by
    rw [hM1]
    refine ⟨Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rH b)),
      Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rH8 b)),
      fun o ho => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (fM_rwN_q837l c b o ho)),
      u64_wa _ (Q772.rwN_write64_q837l _ _ (rC20 b)) (ctx_of8 (by omega))
        (cc_ap (c1 := 0x18) (c2 := 0x20) (by omega) (by omega) (by omega)) (u64_w64_q837l (rC18 b)),
      u64_w64_q837l (Q772.rwN_write64_q837l _ _ (rC20 b))⟩
  have hwH : ∀ b, Q772.Wrote (CarveW p.st.availMeta) (fM (s b) (fB (s false).sp))
      (((M1 b).write64 p.st.availMeta 0#64).write64 (p.st.availMeta + 8#64) 0#64) := fun b => by
    rw [hM1]
    have w1 := Q772.Wrote.w64_q837l (A := CarveW p.st.availMeta) (m := fM (s b) (fB (s false).sp))
      (p.st.availMeta + 40#64) (a := mallocCtxAddr + 0x18#64)
      (fun i hi => Or.inl (ctx18_in (by omega))) (rC18 b)
    have w2 := w1.trans_q837l (Q772.Wrote.w64_q837l (a := mallocCtxAddr + 0x20#64)
      (BitVec.ofNat 64 (p.st.availMetaCount - 1))
      (fun i hi => Or.inl (ctx20_in hi)) (w1.rwN (rC20 b)))
    have w3 := w2.trans_q837l (Q772.Wrote.w64_q837l (a := p.st.availMeta) 0#64
      (fun i hi => Or.inr (inRange_add_q837l (by omega) (by omega))) (w2.rwN (rH b)))
    have w4 := w3.trans_q837l (Q772.Wrote.w64_q837l (a := p.st.availMeta + 8#64) 0#64
      (fun i hi => Or.inr (in16 (by omega) hi)) (w3.rwN (rH8 b)))
    exact w4
  have hoth : ∀ a, CarveW p.st.availMeta a → ¬ env.others a := by
    intro a ha ho
    rcases ha with ha | ha
    · exact env.others_offImage a ho (ctx_byte_fp (by
        left; unfold InRange at ha ⊢
        have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
        have e2 : (mallocCtxAddr + 0x18#64).toNat = 0x1011218 + 0x18 := by
          rw [toNat_add_ofNat_q837l _ _ (by rw [e]; omega), e]
        rw [e2] at ha; rw [e]; omega)).2
    · exact (slotByte c hamS hfl (slot_word hsi hamS (o := 0) (n := 16) (by omega)
        (by rw [← add0]; exact ha)) false).2.2.1 ho
  have hfr := fun b => frameRd c b (hwH b) hoth
  refine retRun hV (fB_ret _) hlt (fun b => c.sp b) hal (fun b => c.ra_ne b _ (by decide) (by decide))
    (A := p.st.availMeta) (Y := (s false).regs.read 30) (fun b => by simp)
    (fun b => (rM1 b).1) (fun b => (rM1 b).2.1) (fun b => (rM1 b).2.2.1)
    (fun b => (hfr b).2.1.trans (c.x30 b)) (fun T hT => ?_)
  clear hV
  have hT' := fun b => (hT b).cast_q837l (c.x30 b).symm (c.sp b).symm rfl (fun _ => rfl)
  refine doneA4 hT' ?_
  refine carveFin4 c hring hc hinit hT' (fun b j hj => ?_) (fun b => by simp)
    (fun b => ((fM_wrote_q837l c b).mono_q837l (fun a h => Or.inl h)).trans_q837l ((hwH b).mono_q837l (fun a h => Or.inr h)))
    (by
      rw [hM1]
      exact Q812AM3.ML.w64 (Q812AM3.ML.w64 (Q812AM3.ML.w64 (Q812AM3.ML.w64
        (fM_ML c) _ _) _ _) _ _) _ _)
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
  · refine retRegs (x := fun j => (s b).regs.read j) _ _ _ _ _ (hfr b).2.2.1 (hfr b).2.2.2 (hfr b).1
      (c.x30 b).symm (fun j h1 h2 h3 => ?_) j hj
    simp (disch := first | decide | assumption) only [uhi_q837l]
    exact fR_hi_q837l _ _ _ j h1 h2 h3
  · exact u64_wa _ (Q772.rwN_write64_q837l _ _ (rM1 b).2.1) (slot_of hsi hamS (o := 8) (by omega))
      (cw_ap hsi hsep habs hamS (o2 := 8) (by omega) (c0 := 0x18) (by omega))
      (u64_wa _ (rM1 b).1 (slot_of0 hsi hamS) (cw_ap0 hsi hsep habs hamS (c0 := 0x18) (by omega))
        (rM1 b).2.2.2.1)
  · exact u64_wa _ (Q772.rwN_write64_q837l _ _ (rM1 b).2.1) (slot_of hsi hamS (o := 8) (by omega))
      (cw_ap hsi hsep habs hamS (o2 := 8) (by omega) (c0 := 0x20) (by omega))
      (u64_wa _ (rM1 b).1 (slot_of0 hsi hamS) (cw_ap0 hsi hsep habs hamS (c0 := 0x20) (by omega))
        (rM1 b).2.2.2.2)
  · exact u64_wa _ (Q772.rwN_write64_q837l _ _ (rM1 b).2.1) (slot_of hsi hamS (o := 8) (by omega))
      (sw_ap0 hsi hamS hamS (o2 := 8) (by omega) (Or.inr (Nat.le_refl _))) (u64_w64_q837l (rM1 b).1)
  · exact u64_w64_q837l (Q772.rwN_write64_q837l _ _ (rM1 b).2.1)


end

end Q812AM4
end

section
-- module Solutions.Q837L.Q812.AllocMetaV4_D
/-!
# q812 `__malloc_alloc_meta`, v4: the run from the entry and the contract

`mainRun4`: as `mainRun`, with the pops and the carve for `QA4`; the slow path and the first
call's initialization have `metaShort p.st 1 = true` (free ring empty, no slot ready), so their
`QA` is `QA4` (`tr_qa4`). `ChachaPolyCt.ml2_allocMetaOk_v4_dev`: the v4 contract;
`ChachaPolyCt.ml2_allocMetaOk_v3_dev2`: the published v3 contract from it.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM4

open Q812AM3
open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem metaShort_00 {st : MallocngState} (h1 : st.freeMetaRing = []) (h2 : st.availMetaCount = 0) :
    metaShort st 1 = true := by
  simp [metaShort, h1, h2]

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The run from the entry, for `QA4`. -/
theorem mainRun4 {k : State → State} (c : AC env p s) (hI : InitK k env p s)
    (hSl : SlowK k env p s) : TR k s s (QA4 env p s) := by
  refine proRun c (fun h1 T hT => ?_) (fun h0 T hT => ?_)
  · rcases hr : p.st.freeMetaRing with _ | ⟨h, t⟩
    · refine emptyPre c hr hT (fun hc T' hT' => carveRun4 c hr hc h1 hT') (fun h0 T' hT' => ?_)
      exact tr_qa4 (metaShort_00 hr h0) (hSl c h1 hr h0 T' hT')
    · rcases t with _ | ⟨y, t'⟩
      · exact popOne4 c hr h1 hT
      · exact popMany4 c hr (List.cons_ne_nil _ _) h1 hT
  · obtain ⟨z1, z2, -⟩ := c.si_q837l.2.2.2.2.2.2.1 h0
    exact tr_qa4 (metaShort_00 z1 z2) (hI c h0 T hT)

end

/-- The v4 contract, from the two remaining paths. -/
theorem allocMeta_of4 (k : State → State) (env : HeapEnv)
    (hI : ∀ p s, InitK k env p s) (hSl : ∀ p s, SlowK k env p s) :
    Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100c0bc#64, 0x100c9a0#64] InMain
      (Arm64Ct.kernelProgram k) 0x100bb2c#64
      (fun (p : MArgs) s =>
        Mng.StateInv p.st ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
        StackOk p.stackLo allocMetaStack s ∧
        (metaShort p.st 1 = true →
          8192 ≤ s.physMemAvail ∧ 8192 ≤ p.B ∧ nextReserveBytes p.st ≤ p.B ∧
          VaRoom s.mem 1 p.B))
      (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5) s₀)
      (fun p (w : MOut) s₀ s =>
        MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
        let m := s.regs.read 0
        Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MBody env p.L w.st w.rs (p.fl ++ [m]) s ∧
        MGrow p.st w.st p.rs w.rs (p.fl ++ [m]) s₀ s ∧
        MapGrowth s₀.mem s.mem (if metaShort p.st 1 then 1 else 0) p.B ∧
        AllocMetaSame p.st w.st ∧
        U64At s.mem m 0#64 ∧ U64At s.mem (m + 8#64) 0#64 ∧
        (∀ a, InMRegion w.st w.rs a → InMRegion p.st p.rs a ∨ s₀.mem.perm a = none) ∧
        (metaShort p.st 1 = false → w.rs = p.rs ∧ w.st.metaAllocShift = p.st.metaAllocShift))  := by
  refine Arm64Ct.ctCallOut_of_treach k (fun p s hpc hrun hld _ hpre hlow => ?_)
  have c : AC env p s :=
    { pc := hpc, run := hrun, ld := hld, eok := fun b => (hpre b).1, dit := fun b => (hpre b).2.1,
      al := fun b => (hpre b).2.2.1, ra := fun b => (hpre b).2.2.2.1,
      pre := fun b => (hpre b).2.2.2.2, low := hlow }
  exact mainRun4 c (hI p s) (hSl p s)

end Q812AM4

open ChachaPolyCt

theorem ChachaPolyCt.ml2_allocMetaOk_v4_dev :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100c0bc#64, 0x100c9a0#64] InMain
        (Arm64Ct.kernelProgram k) 0x100bb2c#64
        (fun (p : MArgs) s =>
          Mng.StateInv p.st ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
          StackOk p.stackLo allocMetaStack s ∧
          (metaShort p.st 1 = true →
            8192 ≤ s.physMemAvail ∧ 8192 ≤ p.B ∧ nextReserveBytes p.st ≤ p.B ∧
            VaRoom s.mem 1 p.B))
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          let m := s.regs.read 0
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MBody env p.L w.st w.rs (p.fl ++ [m]) s ∧
          MGrow p.st w.st p.rs w.rs (p.fl ++ [m]) s₀ s ∧
          MapGrowth s₀.mem s.mem (if metaShort p.st 1 then 1 else 0) p.B ∧
          AllocMetaSame p.st w.st ∧
          U64At s.mem m 0#64 ∧ U64At s.mem (m + 8#64) 0#64 ∧
          (∀ a, InMRegion w.st w.rs a → InMRegion p.st p.rs a ∨ s₀.mem.perm a = none) ∧
          (metaShort p.st 1 = false → w.rs = p.rs ∧ w.st.metaAllocShift = p.st.metaAllocShift))  :=
  fun k hk env => Q812AM4.allocMeta_of4 k env (fun p s => Q812AM3.initK hk p s)
    (fun p s => Q812AM3.slowK_all hk p s)
end

theorem solution : type_of% @ChachaPolyCt.ml2_allocMetaOk_v4_dev := @ChachaPolyCt.ml2_allocMetaOk_v4_dev
