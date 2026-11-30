-- Prove2me | solution 1 for DetANN.Thm11.outer_qry_spec_bounded_lit
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T14:46:50.140884+00:00
-- url     : https://prove2.me/submissions/d1a05ccc-8c23-4b77-85f4-7da51227d542

import Mathlib
import Definitions.hex_91.hex_af.Def_DetANN_Thm11_OuterProg
import Definitions.hex_e9.hex_ff.Def_DetANN_HPIMBSP
import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Definitions.hex_35.hex_c6.Def_PNormRegLib_Exec
import Definitions.hex_6d.hex_cd.Def_DetANN_DataStructure
import Definitions.hex_d9.hex_07.Def_DetANN_HPIMLayout
import Definitions.hex_85.hex_85.Def_DetANN_HPIMWF
import Definitions.hex_fe.hex_c4.Def_PNormRegLib_Reloc
import Definitions.hex_5f.hex_5d.Def_DetANN_HPIMPreBlocks
import Definitions.hex_40.hex_f6.Def_DetANN_HPIMBalProg
import Definitions.hex_03.hex_8d.Def_DetANN_Supplement_EvProg
import Definitions.hex_8c.hex_1e.Def_DetANN_Supplement_PreProg
import Definitions.hex_82.hex_18.Def_DetANN_SignChoice
import Definitions.hex_e5.hex_63.Def_DetANN_Supplement_PreDedup
import Definitions.hex_b4.hex_07.Def_DetANN_Supplement_BlockConstruction
import Definitions.hex_23.hex_23.Def_DetANN_BalancedBlocks
import Definitions.hex_1e.hex_05.Def_PNormRegLib_AddressBound
import Definitions.hex_0a.hex_d9.Def_PNormRegLib_Simulation
import Definitions.hex_7b.hex_b3.Def_DetANN_Sylvester
import Definitions.hex_6a.hex_42.Def_DetANN_SignedBlocks
import Definitions.hex_f3.hex_35.Def_DetANN_Construction
import Definitions.hex_1d.hex_6f.Def_DetANN_Thm11_Stored
import Definitions.hex_ec.hex_3d.Def_DetANN_Thm11_Split
import Definitions.hex_99.hex_b0.Def_DetANN_MGG
import Definitions.hex_71.hex_73.Def_DetANN_Multigraph
import Theorems.hex_d8.hex_dd.Thm_DetANN_theorem_3_2_greedy
import Theorems.hex_79.hex_8d.Thm_DetANN_sylvester_hadamard
import Theorems.hex_21.hex_58.Thm_PNormRegLib_step_eq_exec
import Theorems.hex_6c.hex_bb.Thm_PNormRegLib_bounded_run
import Theorems.hex_d8.hex_a0.Thm_PNormRegLib_sim_exec
import Theorems.hex_e9.hex_b1.Thm_PNormRegLib_sim_halt
import Theorems.hex_6c.hex_0e.Thm_DetANN_Supplement_Thm32_ev_signed_frame
import Theorems.hex_75.hex_cb.Thm_DetANN_Thm11_outer_qry_head
import Theorems.hex_2b.hex_cb.Thm_DetANN_Thm11_outer_qry_time
import Definitions.hex_77.hex_9c.Def_DetANN_TupleFamily

namespace DetANN.HPIM.QP
end DetANN.HPIM.QP
namespace DetANN.HPIM
end DetANN.HPIM
namespace DetANN.HPIM.PP
end DetANN.HPIM.PP
namespace DetANN.HPIM.SegStep
end DetANN.HPIM.SegStep
namespace DetANN.Supplement.Thm32
end DetANN.Supplement.Thm32
namespace DetANN.Thm11
end DetANN.Thm11

-- ===== QP_Work =====
open PNormReg PNormRegLib SmaleNinth

namespace DetANN.HPIM.QP

lemma RAMStep_eq {R : RAMProgram} {s : RAMConfig} {i : RAMInstr} (h : R[s.pc]? = some i) :
    RAMStep R s = coreExec i s := by
  simp only [RAMStep, h]
  cases i <;> rfl

lemma core_get {P : Program} {pc : ℕ} {i : RAMInstr} (h : P[pc]? = some (.core i)) :
    (coreProgram P)[pc]? = some i := by
  simp [coreProgram, List.getElem?_map, h]

lemma step_eq_exec (P : Program) (ω : ℕ → Bool) (s : State) (ins : Instr)
    (hh : s.halted = false) (h : P[s.core.pc]? = some ins) : step P ω s = exec ω ins s := by
  cases ins with
  | core i => simp [step, exec, hh, h, RAMStep_eq (core_get h)]
  | _ => simp [step, exec, hh, h]

lemma run_succ (P : Program) (s : State) (ω : ℕ → Bool) (n : ℕ) :
    run P s ω (n + 1) = run P (step P ω s) ω n := by
  simp [run, Function.iterate_succ_apply]

lemma run_zero (P : Program) (s : State) (ω : ℕ → Bool) : run P s ω 0 = s := rfl

lemma run_add (P : Program) (s : State) (ω : ℕ → Bool) (a b : ℕ) :
    run P s ω (a + b) = run P (run P s ω a) ω b := by
  simp only [run]; rw [add_comm, Function.iterate_add_apply]

lemma run_exec {P : Program} {s : State} {ω : ℕ → Bool} {n : ℕ} {ins : Instr}
    (hh : s.halted = false) (h : P[s.core.pc]? = some ins) :
    run P s ω (n + 1) = run P (exec ω ins s) ω n := by
  rw [run_succ, step_eq_exec P ω s ins hh h]

end DetANN.HPIM.QP

-- ===== PP_Ladder =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth DetANN.HPIM.QP

/-- One step of a host `Q` through instruction `i` of an embedded block. -/
lemma run_exec_at {Q B : Program} {off i : ℕ} {ins : Instr} (hE : Embeds Q B off) {s : State}
    {ω : ℕ → Bool} {n : ℕ} (hh : s.halted = false) (hpc : s.core.pc = off + i)
    (hB : B[i]? = some ins) : run Q s ω (n + 1) = run Q (exec ω ins s) ω n :=
  run_exec hh (by rw [hpc]; exact hE i ins hB)

end DetANN.HPIM.PP

namespace DetANN.HPIM.PP

open PNormReg PNormRegLib DetANN.HPIM.QP

end DetANN.HPIM.PP

-- ===== PP_Prog =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth

/-- The child blocks and their lengths. -/
structure Blocks where
  med : ℕ → Program
  comps : ℕ → Program
  build : ℕ → Program
  bal : ℕ → Program
  Lm : ℕ
  Lc : ℕ
  Lb : ℕ
  Lbal : ℕ

namespace Blocks

/-- Offset of piece 1. -/
def o1 (B : Blocks) : ℕ := 39

/-- Offset of piece 2. -/
def o2 (B : Blocks) : ℕ := 39 + 14

end Blocks

end DetANN.HPIM.PP

-- ===== PP_Basic =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth DetANN.HPIM.QP DetANN

lemma run_succ' (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = step P ω (run P s ω t) := by
  rw [run_add, run_succ, run_zero]

/-- `cellsWritten` over consecutive run segments. -/
lemma cellsWritten_add (P : Program) (s : State) (a b : ℕ) :
    cellsWritten P s (a + b) = cellsWritten P s a ∪ cellsWritten P (run P s detTape a) b := by
  ext c
  simp only [cellsWritten, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, hc⟩
    by_cases hia : i < a
    · exact Or.inl ⟨i, hia, hc⟩
    · refine Or.inr ⟨i - a, by omega, ?_⟩
      rw [← run_add, Nat.add_sub_cancel' (by omega)]; exact hc
  · rintro (⟨i, hi, hc⟩ | ⟨i, hi, hc⟩)
    · exact ⟨i, by omega, hc⟩
    · exact ⟨a + i, by omega, by rw [run_add]; exact hc⟩

lemma cellsWritten_zero (P : Program) (s : State) : cellsWritten P s 0 = ∅ := by
  simp [cellsWritten]

variable (B : Blocks)

end DetANN.HPIM.PP

-- ===== PP_Step =====
namespace DetANN.HPIM.PP

open PNormReg PNormRegLib SmaleNinth DetANN.HPIM.QP DetANN DetANN.HPIM

/-- The cell stored to by instruction `ins` in state `s`. -/
def wcell (ins : Instr) (s : State) : Option (Bool × ℤ) :=
  match ins with
  | .core (.store q _) => some (true, s.core.ptrs q)
  | .integerStore a _ => some (false, s.core.ptrs a)
  | _ => none

lemma cw_exec_at {Q B : Program} {off i : ℕ} {ins : Instr} (hE : Embeds Q B off) {s : State}
    {n : ℕ} (hh : s.halted = false) (hpc : s.core.pc = off + i) (hB : B[i]? = some ins) :
    cellsWritten Q s (n + 1) = (wcell ins s).toFinset ∪ cellsWritten Q (exec detTape ins s) n := by
  have hQ : Q[s.core.pc]? = some ins := by rw [hpc]; exact hE i ins hB
  rw [show n + 1 = 1 + n by omega, cellsWritten_add]
  congr 1
  · simp only [cellsWritten, Finset.range_one, Finset.singleton_biUnion, run_zero, writtenCell, hh,
      Bool.false_eq_true, if_false, hQ]
    cases ins with
    | core i => cases i <;> rfl
    | _ => rfl
  · rw [run_succ, run_zero, DetANN.HPIM.QP.step_eq_exec Q detTape s ins hh hQ]

lemma cw_zero (Q : Program) (s : State) : cellsWritten Q s 0 = ∅ := cellsWritten_zero Q s

end DetANN.HPIM.PP

-- ===== SegStep =====
namespace DetANN.HPIM.SegStep

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.PP

lemma embeds_app_right {Q A B : Program} {o : ℕ} (h : Embeds Q (A ++ B) o) :
    Embeds Q B (o + A.length) := by
  intro i x hx
  have := h (A.length + i) x (by rw [List.getElem?_append_right (by omega)]; simpa using hx)
  rwa [← Nat.add_assoc] at this

lemma embeds_app_left {Q A B : Program} {o : ℕ} (h : Embeds Q (A ++ B) o) : Embeds Q A o := by
  intro i x hx
  exact h i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx)

end DetANN.HPIM.SegStep

-- ===== T32_EvProg =====
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP

lemma len_evA (off : ℕ) : (evA off).length = 43 := rfl

lemma len_fw (off : ℕ) : (fw off).length = 23 := rfl

lemma len_evB (off : ℕ) : (evB off).length = 14 := rfl

lemma ev_len (off : ℕ) : (ev off).length = 80 := by
  simp only [ev, List.length_append, len_evA, len_fw, len_evB]

end DetANN.Supplement.Thm32

-- ===== T11_Emb =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN.Supplement.Thm32 DetANN.HPIM.SegStep

lemma emb_of_eq {Q B : Program} (h : Q = B) : Embeds Q B 0 := fun i x hx => by subst h; simpa using hx

lemma emb_trans {Q M B : Program} {o : ℕ} (h1 : Embeds Q M 0) (h2 : Embeds M B o) : Embeds Q B o :=
  fun i x hx => by simpa using h1 (o + i) x (h2 i x hx)

lemma len_reloc (p : RelocParams) (P : Program) : (reloc p P).length = 2 * P.length := by
  unfold reloc
  induction P with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; ring

lemma len_reloc_ev {p : RelocParams} : (reloc p (ev 0)).length = 160 := by
  rw [len_reloc, ev_len]

lemma len_zeroRegs (r q a b : ℕ) : (zeroRegs r q a b).length = a + b := by
  simp [zeroRegs]

lemma len_oqry0 (c0 Cb K Cp X3 : ℕ) : (oqry0 c0 Cb K Cp X3).length = 37 := rfl

lemma len_oqry1 (c0 Cb K Cp X3 : ℕ) : (oqry1 c0 Cb K Cp X3).length = 58 := rfl

lemma emb_oqry1 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerQryMain c0 Cb K Cp X3) (oqry1 c0 Cb K Cp X3) 197 := by
  have h : Embeds (outerQryMain c0 Cb K Cp X3) (oqry0 c0 Cb K Cp X3 ++ reloc ⟨37, 200, 200, 46, 50, 197⟩ (ev 0) ++ oqry1 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (h)
  simpa only [List.length_append, len_oqry0, len_reloc_ev, Nat.zero_add, Nat.reduceAdd] using h2

lemma len_outerQryMain (c0 Cb K Cp X3 : ℕ) : (outerQryMain c0 Cb K Cp X3).length = 255 := by
  simp only [outerQryMain, List.length_append, len_oqry0, len_oqry1, len_reloc_ev]

lemma emb_qryMain (Qry₃ : Program) (n3 c0 Cb K Cp X3 : ℕ) :
    Embeds (outerQry Qry₃ n3 c0 Cb K Cp X3) (outerQryMain c0 Cb K Cp X3) 0 :=
  embeds_app_left (emb_of_eq rfl)

lemma emb_qryZero (Qry₃ : Program) (n3 c0 Cb K Cp X3 : ℕ) :
    Embeds (outerQry Qry₃ n3 c0 Cb K Cp X3) (zeroRegs 300 300 n3 n3) 255 := by
  have h := embeds_app_left (embeds_app_right (emb_of_eq (rfl : outerQry Qry₃ n3 c0 Cb K Cp X3 = _)))
  simpa only [len_outerQryMain, Nat.zero_add] using h

lemma emb_qryInner (Qry₃ : Program) (n3 c0 Cb K Cp X3 : ℕ) :
    Embeds (outerQry Qry₃ n3 c0 Cb K Cp X3)
      (reloc ⟨255 + 2 * n3, 300, 300, 59, 62, 223⟩ Qry₃) (255 + 2 * n3) := by
  have h := embeds_app_right (embeds_app_right (emb_of_eq (rfl : outerQry Qry₃ n3 c0 Cb K Cp X3 = _)))
  simpa only [len_outerQryMain, len_zeroRegs, Nat.zero_add, two_mul] using h

end DetANN.Thm11

-- ===== T11_QrySeg =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

/-- Window `v`: start writing `𝒜_v q̄`. -/
lemma qv_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 202) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hb0 : s.core.ptrs 23 < s.core.ptrs 5) :
    (run Q s detTape 4).core.pc = 206 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 38 = 0 ∧
      (run Q s detTape 4).core.ptrs 49 = s.core.ptrs 59 - 1 ∧
      (∀ x, x ≠ 38 → x ≠ 49 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 5) hS197 rfl rfl rfl, cw_exec_at (i := 5) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 6) hS197 rfl rfl rfl, cw_exec_at (i := 6) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 7) hS197 rfl rfl rfl, cw_exec_at (i := 7) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS197 rfl rfl rfl, cw_exec_at (i := 8) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- All windows done: answer. -/
lemma qv_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 202) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hb0 : s.core.ptrs 5 ≤ s.core.ptrs 23) :
    (run Q s detTape 2).core.pc = 252 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs 0 = s.core.ptrs 64 ∧
      (∀ x, x ≠ 0 → (run Q s detTape 2).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 5) hS197 rfl rfl rfl, cw_exec_at (i := 5) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 54) hS197 rfl rfl rfl, cw_exec_at (i := 54) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Walk `w`: the source block `J(v, w)` in `W_T`. -/
lemma qw_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (jv sv : ℤ) (s : State)
    (hpc : s.core.pc = 206) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (fi0 : s.integerMemory (s.core.ptrs 37) = jv)
    (fi1 : s.integerMemory (s.core.ptrs 40 + jv) = sv)
    (hb0 : s.core.ptrs 38 < s.core.ptrs 8) :
    (run Q s detTape 6).core.pc = 212 ∧
      (run Q s detTape 6).halted = false ∧
      (run Q s detTape 6).core.ptrs 20 = s.core.ptrs 40 + jv ∧
      (run Q s detTape 6).core.ptrs 33 = jv ∧
      (run Q s detTape 6).core.ptrs 48 = sv + s.core.ptrs 46 ∧
      (run Q s detTape 6).core.ptrs 61 = 0 ∧
      (∀ x, x ≠ 20 → x ≠ 33 → x ≠ 48 → x ≠ 61 → (run Q s detTape 6).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 6).core.regs = s.core.regs ∧
      (run Q s detTape 6).core.mem = s.core.mem ∧
      (run Q s detTape 6).integerMemory = s.integerMemory ∧
      (run Q s detTape 6).work = s.work + 6 ∧
      cellsWritten Q s 6 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 fi0 fi1 hb0 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 37 → im z = jv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = ptrs 40 + jv → im z = sv := fun z hz => hz ▸ fi1
  rw [hpc]
  rw [run_exec_at (i := 9) hS197 rfl rfl rfl, cw_exec_at (i := 9) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 10) hS197 rfl rfl rfl, cw_exec_at (i := 10) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 11) hS197 rfl rfl rfl, cw_exec_at (i := 11) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 12) hS197 rfl rfl rfl, cw_exec_at (i := 12) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 13) hS197 rfl rfl rfl, cw_exec_at (i := 13) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 14) hS197 rfl rfl rfl, cw_exec_at (i := 14) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- `𝒜_v q̄` written: run the inner query. -/
lemma qw_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 206) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hb0 : s.core.ptrs 8 ≤ s.core.ptrs 38) :
    (run Q s detTape 2).core.pc = 255 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 9) hS197 rfl rfl rfl, cw_exec_at (i := 9) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 25) hS197 rfl rfl rfl, cw_exec_at (i := 25) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by simp)⟩

/-- Copy coordinate `l` of block `J(v, w)` into the query cells of `W_v`. -/
lemma ql_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (xv : ℝ) (s : State)
    (hpc : s.core.pc = 212) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (fr0 : s.core.mem (s.core.ptrs 48 + s.core.ptrs 61) = xv)
    (hb0 : s.core.ptrs 61 < s.core.ptrs 51) :
    (run Q s detTape 7).core.pc = 212 ∧
      (run Q s detTape 7).halted = false ∧
      (run Q s detTape 7).core.ptrs 20 = s.core.ptrs 48 + s.core.ptrs 61 ∧
      (run Q s detTape 7).core.ptrs 49 = s.core.ptrs 49 - 1 ∧
      (run Q s detTape 7).core.ptrs 61 = s.core.ptrs 61 + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 49 → x ≠ 61 → (run Q s detTape 7).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 7).core.regs 12 = xv ∧
      (∀ x, x ≠ 12 → (run Q s detTape 7).core.regs x = s.core.regs x) ∧
      (run Q s detTape 7).core.mem (s.core.ptrs 49) = xv ∧
      (∀ z, z ≠ s.core.ptrs 49 → (run Q s detTape 7).core.mem z = s.core.mem z) ∧
      (run Q s detTape 7).integerMemory = s.integerMemory ∧
      (run Q s detTape 7).work = s.work + 7 ∧
      ∀ c ∈ cellsWritten Q s 7, c = (true, s.core.ptrs 49) := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 fr0 hb0 ⊢
  subst hh
  have er0 : ∀ z, z = ptrs 48 + ptrs 61 → mem z = xv := fun z hz => hz ▸ fr0
  rw [hpc]
  rw [run_exec_at (i := 15) hS197 rfl rfl rfl, cw_exec_at (i := 15) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 16) hS197 rfl rfl rfl, cw_exec_at (i := 16) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 17) hS197 rfl rfl rfl, cw_exec_at (i := 17) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [er0]
  rw [run_exec_at (i := 18) hS197 rfl rfl rfl, cw_exec_at (i := 18) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 19) hS197 rfl rfl rfl, cw_exec_at (i := 19) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS197 rfl rfl rfl, cw_exec_at (i := 20) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 21) hS197 rfl rfl rfl, cw_exec_at (i := 21) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

lemma ql_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 212) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hb0 : s.core.ptrs 51 ≤ s.core.ptrs 61) :
    (run Q s detTape 4).core.pc = 206 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 37 = s.core.ptrs 37 + 1 ∧
      (run Q s detTape 4).core.ptrs 38 = s.core.ptrs 38 + 1 ∧
      (∀ x, x ≠ 37 → x ≠ 38 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 15) hS197 rfl rfl rfl, cw_exec_at (i := 15) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 22) hS197 rfl rfl rfl, cw_exec_at (i := 22) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 23) hS197 rfl rfl rfl, cw_exec_at (i := 23) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 24) hS197 rfl rfl rfl, cw_exec_at (i := 24) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Back from the inner query: candidate `x_v` and its row. -/
lemma retq (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (rv : ℤ) (s : State)
    (hpc : s.core.pc = 223) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (fi0 : s.integerMemory (s.core.ptrs 15 + s.core.ptrs 300) = rv) :
    (run Q s detTape 5).core.pc = 228 ∧
      (run Q s detTape 5).halted = false ∧
      (run Q s detTape 5).core.ptrs 19 = s.core.ptrs 300 ∧
      (run Q s detTape 5).core.ptrs 20 = s.core.ptrs 15 + s.core.ptrs 300 ∧
      (run Q s detTape 5).core.ptrs 38 = 0 ∧
      (run Q s detTape 5).core.ptrs 48 = rv ∧
      (∀ x, x ≠ 19 → x ≠ 20 → x ≠ 38 → x ≠ 48 → (run Q s detTape 5).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 5).core.regs 18 = (0 : ℝ) ∧
      (∀ x, x ≠ 18 → (run Q s detTape 5).core.regs x = s.core.regs x) ∧
      (run Q s detTape 5).core.mem = s.core.mem ∧
      (run Q s detTape 5).integerMemory = s.integerMemory ∧
      (run Q s detTape 5).work = s.work + 5 ∧
      cellsWritten Q s 5 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 fi0 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 15 + ptrs 300 → im z = rv := fun z hz => hz ▸ fi0
  rw [hpc]
  rw [run_exec_at (i := 26) hS197 rfl rfl rfl, cw_exec_at (i := 26) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 27) hS197 rfl rfl rfl, cw_exec_at (i := 27) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 28) hS197 rfl rfl rfl, cw_exec_at (i := 28) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0]
  rw [run_exec_at (i := 29) hS197 rfl rfl rfl, cw_exec_at (i := 29) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 30) hS197 rfl rfl rfl, cw_exec_at (i := 30) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

/-- Accumulate `(P_x c − q c)²`. -/
lemma qd_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (pv qv : ℝ) (s : State)
    (hpc : s.core.pc = 228) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (fr0 : s.core.mem (s.core.ptrs 48 + s.core.ptrs 38) = pv)
    (fr1 : s.core.mem (-s.core.ptrs 38 - 1) = qv)
    (hb0 : s.core.ptrs 38 < s.core.ptrs 4) :
    (run Q s detTape 11).core.pc = 228 ∧
      (run Q s detTape 11).halted = false ∧
      (run Q s detTape 11).core.ptrs 20 = -s.core.ptrs 38 - 1 ∧
      (run Q s detTape 11).core.ptrs 38 = s.core.ptrs 38 + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 38 → (run Q s detTape 11).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 11).core.regs 12 = ((pv - qv) * (pv - qv)) ∧
      (run Q s detTape 11).core.regs 15 = qv ∧
      (run Q s detTape 11).core.regs 18 = (s.core.regs 18 + ((pv - qv) * (pv - qv))) ∧
      (∀ x, x ≠ 12 → x ≠ 15 → x ≠ 18 → (run Q s detTape 11).core.regs x = s.core.regs x) ∧
      (run Q s detTape 11).core.mem = s.core.mem ∧
      (run Q s detTape 11).integerMemory = s.integerMemory ∧
      (run Q s detTape 11).work = s.work + 11 ∧
      cellsWritten Q s 11 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 fr0 fr1 hb0 ⊢
  subst hh
  have er0 : ∀ z, z = ptrs 48 + ptrs 38 → mem z = pv := fun z hz => hz ▸ fr0
  have er1 : ∀ z, z = -ptrs 38 - 1 → mem z = qv := fun z hz => hz ▸ fr1
  rw [hpc]
  rw [run_exec_at (i := 31) hS197 rfl rfl rfl, cw_exec_at (i := 31) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 32) hS197 rfl rfl rfl, cw_exec_at (i := 32) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 33) hS197 rfl rfl rfl, cw_exec_at (i := 33) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [er0, er1]
  rw [run_exec_at (i := 34) hS197 rfl rfl rfl, cw_exec_at (i := 34) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 35) hS197 rfl rfl rfl, cw_exec_at (i := 35) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 36) hS197 rfl rfl rfl, cw_exec_at (i := 36) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [er0, er1]
  rw [run_exec_at (i := 37) hS197 rfl rfl rfl, cw_exec_at (i := 37) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 38) hS197 rfl rfl rfl, cw_exec_at (i := 38) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 39) hS197 rfl rfl rfl, cw_exec_at (i := 39) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 40) hS197 rfl rfl rfl, cw_exec_at (i := 40) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 41) hS197 rfl rfl rfl, cw_exec_at (i := 41) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma qd_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 228) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hb0 : s.core.ptrs 4 ≤ s.core.ptrs 38) :
    (run Q s detTape 1).core.pc = 239 ∧
      (run Q s detTape 1).halted = false ∧
      (run Q s detTape 1).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 1).core.regs = s.core.regs ∧
      (run Q s detTape 1).core.mem = s.core.mem ∧
      (run Q s detTape 1).integerMemory = s.integerMemory ∧
      (run Q s detTape 1).work = s.work + 1 ∧
      cellsWritten Q s 1 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 31) hS197 rfl rfl rfl, cw_exec_at (i := 31) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by simp)⟩

/-- First window: take its candidate. -/
lemma qdd_first (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 239) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hb0 : 0 < s.core.ptrs 63) :
    (run Q s detTape 5).core.pc = 248 ∧
      (run Q s detTape 5).halted = false ∧
      (run Q s detTape 5).core.ptrs 63 = 0 ∧
      (run Q s detTape 5).core.ptrs 64 = s.core.ptrs 19 ∧
      (∀ x, x ≠ 63 → x ≠ 64 → (run Q s detTape 5).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 5).core.regs 22 = (s.core.regs 18 + s.core.regs 1) ∧
      (∀ x, x ≠ 22 → (run Q s detTape 5).core.regs x = s.core.regs x) ∧
      (run Q s detTape 5).core.mem = s.core.mem ∧
      (run Q s detTape 5).integerMemory = s.integerMemory ∧
      (run Q s detTape 5).work = s.work + 5 ∧
      cellsWritten Q s 5 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 42) hS197 rfl rfl rfl, cw_exec_at (i := 42) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 43) hS197 rfl rfl rfl, cw_exec_at (i := 43) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 44) hS197 rfl rfl rfl, cw_exec_at (i := 44) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 45) hS197 rfl rfl rfl, cw_exec_at (i := 45) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 46) hS197 rfl rfl rfl, cw_exec_at (i := 46) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

/-- Not closer: keep the answer. -/
lemma qcmp_keep (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 239) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hb0 : s.core.ptrs 63 ≤ 0)
    (hb1 : (s.core.regs 22 - s.core.regs 18) ≤ 0) :
    (run Q s detTape 3).core.pc = 248 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 3).core.regs 8 = (s.core.regs 22 - s.core.regs 18) ∧
      (∀ x, x ≠ 8 → (run Q s detTape 3).core.regs x = s.core.regs x) ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hb0 hb1 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 42) hS197 rfl rfl rfl, cw_exec_at (i := 42) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS197 rfl rfl rfl, cw_exec_at (i := 47) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 48) hS197 rfl rfl rfl, cw_exec_at (i := 48) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

/-- Strictly closer: take the new candidate. -/
lemma qcmp_new (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 239) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hb0 : s.core.ptrs 63 ≤ 0)
    (hb1 : ¬ (s.core.regs 22 - s.core.regs 18) ≤ 0) :
    (run Q s detTape 5).core.pc = 248 ∧
      (run Q s detTape 5).halted = false ∧
      (run Q s detTape 5).core.ptrs 64 = s.core.ptrs 19 ∧
      (∀ x, x ≠ 64 → (run Q s detTape 5).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 5).core.regs 8 = (s.core.regs 22 - s.core.regs 18) ∧
      (run Q s detTape 5).core.regs 22 = (s.core.regs 18 + s.core.regs 1) ∧
      (∀ x, x ≠ 8 → x ≠ 22 → (run Q s detTape 5).core.regs x = s.core.regs x) ∧
      (run Q s detTape 5).core.mem = s.core.mem ∧
      (run Q s detTape 5).integerMemory = s.integerMemory ∧
      (run Q s detTape 5).work = s.work + 5 ∧
      cellsWritten Q s 5 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hb0 hb1 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 42) hS197 rfl rfl rfl, cw_exec_at (i := 42) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS197 rfl rfl rfl, cw_exec_at (i := 47) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 48) hS197 rfl rfl rfl, cw_exec_at (i := 48) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 49) hS197 rfl rfl rfl, cw_exec_at (i := 49) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 50) hS197 rfl rfl rfl, cw_exec_at (i := 50) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

/-- Next window. -/
lemma qn (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 248) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1) :
    (run Q s detTape 3).core.pc = 202 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 23 = s.core.ptrs 23 + 1 ∧
      (run Q s detTape 3).core.ptrs 59 = s.core.ptrs 59 + s.core.ptrs 58 ∧
      (∀ x, x ≠ 23 → x ≠ 59 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS197 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 51) hS197 rfl rfl rfl, cw_exec_at (i := 51) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 52) hS197 rfl rfl rfl, cw_exec_at (i := 52) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 53) hS197 rfl rfl rfl, cw_exec_at (i := 53) hS197 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

end DetANN.Thm11

-- ===== T11_Loop =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

/-- The generic counted loop at head `H`: `n - t` rounds of at most `B` steps each. -/
lemma loop11 {Q : Program} {H : ℕ} (Inv : ℕ → State → Prop) (n B : ℕ)
    (hstep : ∀ t s, t < n → Inv t s → s.core.pc = H → s.halted = false →
      ∃ u, u ≤ B ∧ (run Q s detTape u).core.pc = H ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧ Inv (t + 1) (run Q s detTape u)) :
    ∀ k t s, t + k = n → Inv t s → s.core.pc = H → s.halted = false →
      ∃ u, u ≤ k * B ∧ (run Q s detTape u).core.pc = H ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧ Inv n (run Q s detTape u) := by
  intro k
  induction k with
  | zero =>
    intro t s h hI hpc hh
    have : t = n := by omega
    subst this
    exact ⟨0, by simp, by rw [run_zero]; exact hpc, by rw [run_zero]; exact hh, by rw [run_zero]; rfl,
      by rw [run_zero]; exact hI⟩
  | succ k ih =>
    intro t s h hI hpc hh
    obtain ⟨u, hu, a1, a2, a3, a4⟩ := hstep t s (by omega) hI hpc hh
    obtain ⟨u', hu', b1, b2, b3, b4⟩ := ih (t + 1) _ (by omega) a4 a1 a2
    refine ⟨u + u', by rw [Nat.succ_mul]; omega, ?_⟩
    rw [run_add]
    exact ⟨b1, b2, by rw [b3, a3]; ring, b4⟩

end DetANN.Thm11

-- ===== T11_QryLoops =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0)

include hE

/-- **QL**: copy `y l` (cells `src + l`, `l < L`) to `dst − l`, then on to the next walk. -/
lemma ql_loop (L : ℕ) (src dst : ℤ) (y : ℕ → ℝ) (hsep : ∀ l l' : ℕ, l < L → l' < L → src + l ≠ dst - l')
    (s : State) (hpc : s.core.pc = 212) (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0)
    (h1 : s.core.ptrs 1 = 1) (h48 : s.core.ptrs 48 = src) (h49 : s.core.ptrs 49 = dst)
    (h51 : s.core.ptrs 51 = L) (h61 : s.core.ptrs 61 = 0) (hy : ∀ l : ℕ, l < L → s.core.mem (src + l) = y l) :
    ∃ u, u ≤ 7 * L + 4 ∧ (run Q s detTape u).core.pc = 206 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (∀ l : ℕ, l < L → (run Q s detTape u).core.mem (dst - l) = y l) ∧
      (∀ z, (∀ l : ℕ, l < L → z ≠ dst - l) → (run Q s detTape u).core.mem z = s.core.mem z) ∧
      (run Q s detTape u).integerMemory = s.integerMemory ∧
      (run Q s detTape u).core.ptrs 49 = dst - L ∧
      (run Q s detTape u).core.ptrs 37 = s.core.ptrs 37 + 1 ∧
      (run Q s detTape u).core.ptrs 38 = s.core.ptrs 38 + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 37 → x ≠ 38 → x ≠ 49 → x ≠ 61 → (run Q s detTape u).core.ptrs x = s.core.ptrs x) ∧
      (∀ x, x ≠ 12 → (run Q s detTape u).core.regs x = s.core.regs x) := by
  let Inv : ℕ → State → Prop := fun t st =>
    st.core.ptrs 61 = t ∧ st.core.ptrs 49 = dst - t ∧
      (∀ x, x ≠ 20 → x ≠ 49 → x ≠ 61 → st.core.ptrs x = s.core.ptrs x) ∧
      (∀ x, x ≠ 12 → st.core.regs x = s.core.regs x) ∧
      (∀ l : ℕ, l < t → st.core.mem (dst - l) = y l) ∧
      (∀ z, (∀ l : ℕ, l < t → z ≠ dst - l) → st.core.mem z = s.core.mem z) ∧
      st.integerMemory = s.integerMemory
  have hI0 : Inv 0 s := ⟨by rw [h61]; rfl, by rw [h49]; simp, fun _ _ _ _ => rfl, fun _ _ => rfl,
    fun l hl => absurd hl (by omega), fun _ _ => rfl, rfl⟩
  have hstep : ∀ t st, t < L → Inv t st → st.core.pc = 212 → st.halted = false →
      ∃ u, u ≤ 7 ∧ (run Q st detTape u).core.pc = 212 ∧ (run Q st detTape u).halted = false ∧
        (run Q st detTape u).work = st.work + u ∧ Inv (t + 1) (run Q st detTape u) := by
    intro t st ht ⟨i61, i49, iP, iR, iM, iO, iI⟩ hpc' hh'
    have p : ∀ x, x ≠ 20 → x ≠ 49 → x ≠ 61 → st.core.ptrs x = s.core.ptrs x := iP
    have hsrc : st.core.mem (st.core.ptrs 48 + st.core.ptrs 61) = y t := by
      rw [p 48 (by norm_num) (by norm_num) (by norm_num), h48, i61,
        iO _ (fun l hl => hsep t l ht (by omega))]
      exact hy t ht
    obtain ⟨a1, a2, -, a49, a61, aP, -, aR, aM, aMo, aI, aW, -⟩ :=
      ql_step Q c0 Cb K Cp X3 hE (y t) st hpc' hh' ((p 0 (by norm_num) (by norm_num) (by norm_num)).trans h0)
        ((p 1 (by norm_num) (by norm_num) (by norm_num)).trans h1) hsrc
        (by rw [i61, p 51 (by norm_num) (by norm_num) (by norm_num), h51]; exact_mod_cast ht)
    rw [i49] at aM aMo
    refine ⟨7, le_rfl, a1, a2, aW, by rw [a61, i61]; push_cast; ring, by rw [a49, i49]; push_cast; ring,
      fun x h20 h49' h61' => by rw [aP x h20 h49' h61']; exact iP x h20 h49' h61',
      fun x h12 => by rw [aR x h12]; exact iR x h12, ?_, ?_, by rw [aI]; exact iI⟩
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · rw [aMo _ (by omega)]; exact iM l hl
      · exact aM
    · intro z hz
      rw [aMo z (hz t (by omega))]
      exact iO z (fun l hl => hz l (by omega))
  obtain ⟨u, hu, b1, b2, b3, b4⟩ := loop11 Inv L 7 hstep L 0 s (by omega) hI0 hpc hh
  obtain ⟨i61, i49, iP, iR, iM, iO, iI⟩ := b4
  set s1 := run Q s detTape u with hs1
  have p : ∀ x, x ≠ 20 → x ≠ 49 → x ≠ 61 → s1.core.ptrs x = s.core.ptrs x := iP
  obtain ⟨c1, c2, c37, c38, cP, cR, cM, cI, cW, -⟩ := ql_exit Q c0 Cb K Cp X3 hE s1 b1 b2
    ((p 0 (by norm_num) (by norm_num) (by norm_num)).trans h0) ((p 1 (by norm_num) (by norm_num) (by norm_num)).trans h1)
    (by rw [i61, p 51 (by norm_num) (by norm_num) (by norm_num), h51])
  refine ⟨u + 4, by omega, ?_⟩
  rw [run_add, ← hs1]
  refine ⟨c1, c2, by rw [cW, b3]; ring, fun l hl => by rw [cM]; exact iM l hl, fun z hz => by rw [cM]; exact iO z hz,
    by rw [cI, iI], by rw [cP 49 (by norm_num) (by norm_num), i49],
    by rw [c37, p 37 (by norm_num) (by norm_num) (by norm_num)], by rw [c38, p 38 (by norm_num) (by norm_num) (by norm_num)],
    fun x h20 h37 h38 h49 h61 => by rw [cP x h37 h38]; exact iP x h20 h49 h61,
    fun x h12 => by rw [cR]; exact iR x h12⟩

lemma idx_lt_mul {t l L W : ℕ} (ht : t < W) (hl : l < L) : t * L + l < W * L := by
  calc t * L + l < t * L + L := by omega
    _ = (t + 1) * L := by ring
    _ ≤ W * L := Nat.mul_le_mul_right _ (by omega)

/-- **QW** (window `v`): for every walk `w < 16^ℓ`, copy block `J w` of `W_T` (cells `b_T + J w·L + l`)
to the query cells `b_v − 1 − (w L + l)` of the window, then enter the subroutine. -/
lemma qw_loop (W16 L dp : ℕ) (wp0 wLB bT bv : ℤ) (J : ℕ → ℕ) (hJ : ∀ w : ℕ, w < W16 → J w < dp)
    (y : ℕ → ℕ → ℝ) (hsep : bT + ((dp * L : ℕ) : ℤ) < bv - ((W16 * L : ℕ) : ℤ))
    (s : State) (hpc : s.core.pc = 206) (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0)
    (h1 : s.core.ptrs 1 = 1) (h8 : s.core.ptrs 8 = W16) (h37 : s.core.ptrs 37 = wp0)
    (h38 : s.core.ptrs 38 = 0) (h40 : s.core.ptrs 40 = wLB) (h46 : s.core.ptrs 46 = bT)
    (h49 : s.core.ptrs 49 = bv - 1) (h51 : s.core.ptrs 51 = L)
    (hW : ∀ w : ℕ, w < W16 → s.integerMemory (wp0 + w) = J w)
    (hLT : ∀ j : ℕ, j < dp → s.integerMemory (wLB + j) = (j : ℤ) * L)
    (hy : ∀ j : ℕ, j < dp → ∀ l : ℕ, l < L → s.core.mem (bT + ((j * L + l : ℕ) : ℤ)) = y j l) :
    ∃ u, u ≤ W16 * (7 * L + 10) + 2 ∧ (run Q s detTape u).core.pc = 255 ∧
      (run Q s detTape u).halted = false ∧ (run Q s detTape u).work = s.work + u ∧
      (∀ w : ℕ, w < W16 → ∀ l : ℕ, l < L →
        (run Q s detTape u).core.mem (bv - 1 - ((w * L + l : ℕ) : ℤ)) = y (J w) l) ∧
      (∀ z, (∀ c : ℕ, c < W16 * L → z ≠ bv - 1 - c) → (run Q s detTape u).core.mem z = s.core.mem z) ∧
      (run Q s detTape u).integerMemory = s.integerMemory ∧
      (run Q s detTape u).core.ptrs 37 = wp0 + W16 ∧
      (∀ x, x ≠ 20 → x ≠ 33 → x ≠ 37 → x ≠ 38 → x ≠ 48 → x ≠ 49 → x ≠ 61 →
        (run Q s detTape u).core.ptrs x = s.core.ptrs x) ∧
      (∀ x, x ≠ 12 → (run Q s detTape u).core.regs x = s.core.regs x) := by
  let Inv : ℕ → State → Prop := fun t st =>
    st.core.ptrs 38 = t ∧ st.core.ptrs 37 = wp0 + t ∧ st.core.ptrs 49 = bv - 1 - ((t * L : ℕ) : ℤ) ∧
      (∀ x, x ≠ 20 → x ≠ 33 → x ≠ 37 → x ≠ 38 → x ≠ 48 → x ≠ 49 → x ≠ 61 → st.core.ptrs x = s.core.ptrs x) ∧
      (∀ x, x ≠ 12 → st.core.regs x = s.core.regs x) ∧
      (∀ w : ℕ, w < t → ∀ l : ℕ, l < L → st.core.mem (bv - 1 - ((w * L + l : ℕ) : ℤ)) = y (J w) l) ∧
      (∀ z, (∀ c : ℕ, c < t * L → z ≠ bv - 1 - c) → st.core.mem z = s.core.mem z) ∧
      st.integerMemory = s.integerMemory
  have hI0 : Inv 0 s := ⟨by rw [h38]; rfl, by rw [h37]; simp, by rw [h49]; simp, fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ => rfl, fun w hw => absurd hw (by omega), fun _ _ => rfl, rfl⟩
  have hstep : ∀ t st, t < W16 → Inv t st → st.core.pc = 206 → st.halted = false →
      ∃ u, u ≤ 7 * L + 10 ∧ (run Q st detTape u).core.pc = 206 ∧ (run Q st detTape u).halted = false ∧
        (run Q st detTape u).work = st.work + u ∧ Inv (t + 1) (run Q st detTape u) := by
    intro t st ht ⟨i38, i37, i49, iP, iR, iM, iO, iI⟩ hpc' hh'
    have p : ∀ x, x ≠ 20 → x ≠ 33 → x ≠ 37 → x ≠ 38 → x ≠ 48 → x ≠ 49 → x ≠ 61 →
        st.core.ptrs x = s.core.ptrs x := iP
    have p0 : st.core.ptrs 0 = 0 := (p 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h0
    have p1 : st.core.ptrs 1 = 1 := (p 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h1
    have hJt := hJ t ht
    have hLt : t * L + L ≤ W16 * L := by
      have := Nat.mul_le_mul_right L (show t + 1 ≤ W16 by omega); rwa [Nat.add_mul, one_mul] at this
    obtain ⟨a1, a2, -, a33, a48, a61, aP, aR, aM, aI, aW, -⟩ := qw_head Q c0 Cb K Cp X3 hE (J t) ((J t : ℤ) * L) st hpc' hh'
      p0 p1 (by rw [i37, iI]; exact hW t ht)
      (by rw [p 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h40, iI]; exact hLT _ hJt)
      (by rw [i38, p 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h8]; exact_mod_cast ht)
    set s1 := run Q st detTape 6 with hs1
    have q46 : st.core.ptrs 46 = bT := (p 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h46
    rw [q46] at a48
    have hdpL : J t * L + L ≤ dp * L := by
      have := Nat.mul_le_mul_right L (show J t + 1 ≤ dp by omega); rwa [Nat.add_mul, one_mul] at this
    have hdpL' : ((J t : ℕ) : ℤ) * L + L ≤ (dp : ℤ) * L := by exact_mod_cast hdpL
    have hLt' : (t : ℤ) * L + L ≤ (W16 : ℤ) * L := by exact_mod_cast hLt
    obtain ⟨u2, hu2, b1, b2, b3, bM, bO, bI, b49, b37, b38, bP, bR⟩ :=
      ql_loop Q c0 Cb K Cp X3 hE L ((J t : ℤ) * L + bT) (bv - 1 - ((t * L : ℕ) : ℤ)) (y (J t))
        (fun l l' hl hl' => by
          have hl1 : (l : ℤ) < L := by exact_mod_cast hl
          have hl2 : (l' : ℤ) < L := by exact_mod_cast hl'
          push_cast at hsep ⊢
          intro h; linarith only [h, hsep, hl1, hl2, hdpL', hLt'])
        s1 a1 a2 (by rw [aP 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), p0])
        (by rw [aP 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num), p1]) a48
        (by rw [aP 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num), i49])
        (by rw [aP 51 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
          p 51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h51]) a61
        (fun l hl => by
          have hl1 : (l : ℤ) < L := by exact_mod_cast hl
          rw [aM, iO _ (fun c hc => by
            have hc1 : (c : ℤ) < (t : ℤ) * L := by exact_mod_cast hc
            push_cast at hsep
            intro h; linarith only [h, hsep, hl1, hdpL', hLt', hc1])]
          rw [show (J t : ℤ) * L + bT + l = bT + ((J t * L + l : ℕ) : ℤ) by push_cast; ring]
          exact hy _ hJt l hl)
    refine ⟨6 + u2, by omega, ?_⟩
    rw [run_add, ← hs1]
    have q38 : s1.core.ptrs 38 = t := by rw [aP 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num), i38]
    have q37 : s1.core.ptrs 37 = wp0 + t := by rw [aP 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num), i37]
    refine ⟨b1, b2, by rw [b3, aW]; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [b38, q38]; push_cast; ring
    · rw [b37, q37]; push_cast; ring
    · rw [b49]; push_cast; ring
    · intro x h20 h33 h37 h38 h48 h49 h61
      rw [bP x h20 h37 h38 h49 h61, aP x h20 h33 h48 h61]; exact iP x h20 h33 h37 h38 h48 h49 h61
    · intro x h12; rw [bR x h12, aR]; exact iR x h12
    · intro w hw l hl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | rfl
      · have hwl : w * L + l < t * L := by
          exact idx_lt_mul Q c0 Cb K Cp X3 hE hw hl
        rw [bO _ (fun l' hl' => by
          have h1 : ((w * L + l : ℕ) : ℤ) < ((t * L : ℕ) : ℤ) := by exact_mod_cast hwl
          intro h; push_cast at h h1; linarith only [h, h1])]
        rw [aM]; exact iM w hw l hl
      · have := bM l hl
        rw [show bv - 1 - ((w * L + l : ℕ) : ℤ) = bv - 1 - ((w * L : ℕ) : ℤ) - l by push_cast; ring]
        exact this
    · intro z hz
      rw [bO z (fun l hl => by
        have := hz (t * L + l) (by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left hl _)
        intro h; apply this; rw [h]; push_cast; ring), aM]
      exact iO z (fun c hc => hz c (lt_of_lt_of_le hc (Nat.mul_le_mul_right _ (Nat.le_succ t))))
    · rw [bI, aI]; exact iI
  obtain ⟨u, hu, c1, c2, c3, c4⟩ := loop11 Inv W16 (7 * L + 10) hstep W16 0 s (by omega) hI0 hpc hh
  obtain ⟨i38, i37, i49, iP, iR, iM, iO, iI⟩ := c4
  set s2 := run Q s detTape u with hs2
  have p : ∀ x, x ≠ 20 → x ≠ 33 → x ≠ 37 → x ≠ 38 → x ≠ 48 → x ≠ 49 → x ≠ 61 →
      s2.core.ptrs x = s.core.ptrs x := iP
  obtain ⟨d1, d2, dP, dR, dM, dI, dW, -⟩ := qw_exit Q c0 Cb K Cp X3 hE s2 c1 c2
    ((p 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h0)
    ((p 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h1)
    (by rw [i38, p 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h8])
  refine ⟨u + 2, by omega, ?_⟩
  rw [run_add, ← hs2]
  refine ⟨d1, d2, by rw [dW, c3]; ring, fun w hw l hl => by rw [dM]; exact iM w hw l hl,
    fun z hz => by rw [dM]; exact iO z hz, by rw [dI, iI], by rw [dP, i37],
    fun x h20 h33 h37 h38 h48 h49 h61 => by rw [dP]; exact iP x h20 h33 h37 h38 h48 h49 h61,
    fun x h12 => by rw [dR]; exact iR x h12⟩

/-- **QD**: `regs 18 := ∑_{c<d} (p c − q c)²`, with `p c` at `src + c` and `q c` at `−1 − c`. -/
lemma qd_loop (d : ℕ) (src : ℤ) (p qq : ℕ → ℝ) (s : State) (hpc : s.core.pc = 228) (hh : s.halted = false)
    (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h4 : s.core.ptrs 4 = d) (h38 : s.core.ptrs 38 = 0)
    (h48 : s.core.ptrs 48 = src) (h18 : s.core.regs 18 = 0)
    (hp : ∀ c : ℕ, c < d → s.core.mem (src + c) = p c) (hq : ∀ c : ℕ, c < d → s.core.mem (-1 - c) = qq c) :
    ∃ u, u ≤ 11 * d + 1 ∧ (run Q s detTape u).core.pc = 239 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.regs 18 = ∑ c ∈ Finset.range d, (p c - qq c) * (p c - qq c) ∧
      (run Q s detTape u).core.mem = s.core.mem ∧ (run Q s detTape u).integerMemory = s.integerMemory ∧
      (∀ x, x ≠ 20 → x ≠ 38 → (run Q s detTape u).core.ptrs x = s.core.ptrs x) ∧
      (∀ x, x ≠ 12 → x ≠ 15 → x ≠ 18 → (run Q s detTape u).core.regs x = s.core.regs x) := by
  let Inv : ℕ → State → Prop := fun t st =>
    st.core.ptrs 38 = t ∧ (∀ x, x ≠ 20 → x ≠ 38 → st.core.ptrs x = s.core.ptrs x) ∧
      (∀ x, x ≠ 12 → x ≠ 15 → x ≠ 18 → st.core.regs x = s.core.regs x) ∧
      st.core.regs 18 = ∑ c ∈ Finset.range t, (p c - qq c) * (p c - qq c) ∧
      st.core.mem = s.core.mem ∧ st.integerMemory = s.integerMemory
  have hI0 : Inv 0 s := ⟨by rw [h38]; rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, by rw [h18]; simp, rfl, rfl⟩
  have hstep : ∀ t st, t < d → Inv t st → st.core.pc = 228 → st.halted = false →
      ∃ u, u ≤ 11 ∧ (run Q st detTape u).core.pc = 228 ∧ (run Q st detTape u).halted = false ∧
        (run Q st detTape u).work = st.work + u ∧ Inv (t + 1) (run Q st detTape u) := by
    intro t st ht ⟨i38, iP, iR, i18, iM, iI⟩ hpc' hh'
    obtain ⟨a1, a2, -, a38, aP, -, -, a18, aR, aM, aI, aW, -⟩ := qd_step Q c0 Cb K Cp X3 hE (p t) (qq t) st hpc' hh'
      ((iP 0 (by norm_num) (by norm_num)).trans h0) ((iP 1 (by norm_num) (by norm_num)).trans h1)
      (by rw [iM, iP 48 (by norm_num) (by norm_num), h48, i38]; exact hp t ht)
      (by rw [iM, i38, show -((t : ℕ) : ℤ) - 1 = -1 - (t : ℤ) by ring]; exact hq t ht)
      (by rw [i38, iP 4 (by norm_num) (by norm_num), h4]; exact_mod_cast ht)
    refine ⟨11, le_rfl, a1, a2, aW, by rw [a38, i38]; push_cast; ring,
      fun x h20 h38' => by rw [aP x h20 h38']; exact iP x h20 h38',
      fun x h12 h15 h18' => by rw [aR x h12 h15 h18']; exact iR x h12 h15 h18', ?_, by rw [aM, iM], by rw [aI, iI]⟩
    rw [a18, i18, Finset.sum_range_succ]
  obtain ⟨u, hu, b1, b2, b3, b4⟩ := loop11 Inv d 11 hstep d 0 s (by omega) hI0 hpc hh
  obtain ⟨i38, iP, iR, i18, iM, iI⟩ := b4
  set s1 := run Q s detTape u with hs1
  obtain ⟨c1, c2, cP, cR, cM, cI, cW, -⟩ := qd_exit Q c0 Cb K Cp X3 hE s1 b1 b2
    ((iP 0 (by norm_num) (by norm_num)).trans h0) ((iP 1 (by norm_num) (by norm_num)).trans h1)
    (by rw [i38, iP 4 (by norm_num) (by norm_num), h4])
  refine ⟨u + 1, by omega, ?_⟩
  rw [run_add, ← hs1]
  exact ⟨c1, c2, by rw [cW, b3]; ring, by rw [cR, i18], by rw [cM, iM], by rw [cI, iI],
    fun x h20 h38' => by rw [cP]; exact iP x h20 h38', fun x h12 h15 h18' => by rw [cR]; exact iR x h12 h15 h18'⟩

end DetANN.Thm11

-- ===== T32_Assembly =====
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

section Input

variable {m N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin m)) (δ : ℝ)

lemma inp_im0 : (inputState Y δ).integerMemory 0 = N := by
  simp [inputState, PNormReg.initState]

lemma inp_im1 : (inputState Y δ).integerMemory 1 = m := by
  simp [inputState, PNormReg.initState]

end Input

end DetANN.Supplement.Thm32

-- ===== T11_PairFrame =====
namespace DetANN.Thm11

open PNormReg PNormRegLib SmaleNinth

lemma pair_frame (p : RelocParams) (ω : ℕ → Bool) (nR nQ : ℕ) (ins : Instr) (hok : InstrOK nR nQ ins)
    (r : State) :
    (∀ x, (∀ q < nQ, x ≠ p.qoff + q) → x ≠ p.tmp →
      (exec ω (p.pair ins).2 (exec ω (p.pair ins).1 r)).core.ptrs x = r.core.ptrs x) ∧
    (∀ x, (∀ i < nR, x ≠ p.roff + i) →
      (exec ω (p.pair ins).2 (exec ω (p.pair ins).1 r)).core.regs x = r.core.regs x) := by
  constructor
  · intro x hx ht
    have hx' : ∀ q, q < nQ → (x = p.qoff + q) = False := fun q hq => eq_false (hx q hq)
    cases ins with
    | core i =>
      cases i <;> simp only [InstrOK] at hok <;> (try casesm* _ ∧ _) <;>
        simp (disch := assumption) [RelocParams.pair, RelocParams.noop, exec, coreExec, Function.update_apply,
          hx', ht] <;> split_ifs <;> rfl
    | _ => simp only [InstrOK] at hok <;> (try casesm* _ ∧ _) <;>
        simp (disch := assumption) [RelocParams.pair, RelocParams.noop, exec, coreExec, Function.update_apply,
          hx', ht]
  · intro x hx
    have hx' : ∀ i, i < nR → (x = p.roff + i) = False := fun i hi => eq_false (hx i hi)
    cases ins with
    | core i =>
      cases i <;> simp only [InstrOK] at hok <;> (try casesm* _ ∧ _) <;>
        simp (disch := assumption) [RelocParams.pair, RelocParams.noop, exec, coreExec, Function.update_apply,
          hx'] <;> split_ifs <;> rfl
    | _ => simp only [InstrOK] at hok <;> (try casesm* _ ∧ _) <;>
        simp (disch := assumption) [RelocParams.pair, RelocParams.noop, exec, coreExec, Function.update_apply,
          hx']

end DetANN.Thm11

-- ===== T11_RelocF =====
open PNormReg PNormRegLib SmaleNinth DetANN

namespace T11RelocFAux

lemma stepE {P : Program} {ω : ℕ → Bool} {s : State} {ins : Instr}
    (hh : s.halted = false) (h : P[s.core.pc]? = some ins) : step P ω s = exec ω ins s :=
  step_eq_exec P ω s ins hh h

lemma bounded_step {P : Program} {ω : ℕ → Bool} {X : ℤ} {s : State} (hs : PBounded X s)
    (hlit : LitBound P X) (hX : 1 ≤ X) : PBounded (2 * X) (step P ω s) := by
  have := bounded_run P ω X s hs hlit hX 1
  rwa [pow_one, mul_comm] at this

lemma LitBound.mono' {P : Program} {L L' : ℤ} (h : LitBound P L) (hL : L ≤ L') : LitBound P L' :=
  fun q c hc => (h q c hc).trans hL

/-- At a missing or `accept`/`reject` instruction the machine is stuck: only `work` changes. -/
def Stuck (P : Program) (pc : ℕ) : Prop :=
  P[pc]? = none ∨ P[pc]? = some (.core .accept) ∨ P[pc]? = some (.core .reject)

lemma run_stuck {P : Program} {ω : ℕ → Bool} {s : State} (hh : s.halted = false)
    (hs : Stuck P s.core.pc) : ∀ t, (run P s ω t).halted = false ∧ (run P s ω t).core.pc = s.core.pc
  | 0 => ⟨hh, rfl⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := run_stuck (ω := ω) hh hs t
    have key : ∀ u : State, u.halted = false → u.core.pc = s.core.pc →
        (step P ω u).halted = false ∧ (step P ω u).core.pc = s.core.pc := by
      intro u hu hp
      rcases hs with h | h | h
      · rw [← hp] at h; simp [step, hu, h]; exact hp
      · rw [← hp] at h; rw [stepE hu h]; simp [exec, coreExec, hu, hp]
      · rw [← hp] at h; rw [stepE hu h]; simp [exec, coreExec, hu, hp]
    have : run P s ω (t + 1) = step P ω (run P s ω t) := by
      simp only [run, Function.iterate_succ_apply']
    rw [this]
    exact key _ h1 h2

lemma run_succ (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = run P (step P ω s) ω t := by
  simp only [run, Function.iterate_succ_apply]

lemma run_add (P : Program) (s : State) (ω : ℕ → Bool) (t u : ℕ) :
    run P s ω (t + u) = run P (run P s ω u) ω t := by
  simp only [run, Function.iterate_add_apply]

/-- A halted state stutters forever. -/
lemma run_of_halted {P : Program} {ω : ℕ → Bool} {s : State} (h : s.halted = true) :
    ∀ t, run P s ω t = s
  | 0 => rfl
  | t + 1 => by rw [run_succ, show step P ω s = s by simp [step, h]]; exact run_of_halted h t

lemma getElem?_pairs {α β : Type*} (f g : α → β) :
    ∀ (L : List α) (i : ℕ), (L.flatMap fun x => [f x, g x])[2 * i]? = L[i]?.map f ∧
      (L.flatMap fun x => [f x, g x])[2 * i + 1]? = L[i]?.map g
  | [], i => by simp
  | a :: L, 0 => by simp
  | a :: L, i + 1 => by
    obtain ⟨h1, h2⟩ := getElem?_pairs f g L i
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      show 2 * (i + 1) = 2 * i + 1 + 1 by ring, show 2 * i + 1 + 1 + 1 = 2 * i + 1 + 1 + 1 from rfl,
      List.getElem?_cons_succ, List.length_cons]
    exact ⟨h1, h2⟩

lemma reloc_fetch {p : RelocParams} {P Q : Program} {pc : ℕ} {ins : Instr}
    (hE : Embeds Q (reloc p P) p.cOff) (h : P[pc]? = some ins) :
    Q[p.cOff + 2 * pc]? = some (p.pair ins).1 ∧ Q[p.cOff + 2 * pc + 1]? = some (p.pair ins).2 := by
  obtain ⟨h1, h2⟩ := getElem?_pairs (fun ins => (p.pair ins).1) (fun ins => (p.pair ins).2) P pc
  rw [h] at h1 h2
  exact ⟨hE _ _ h1, by rw [add_assoc]; exact hE _ _ h2⟩

/-- The preparation instruction only advances the program counter (and may set `tmp`). -/
lemma prep_exec (p : RelocParams) (ω : ℕ → Bool) (ins : Instr) (r : State) :
    (exec ω (p.pair ins).1 r).halted = r.halted ∧
      (exec ω (p.pair ins).1 r).core.pc = r.core.pc + 1 := by
  cases ins with
  | core i => cases i <;> simp [RelocParams.pair, RelocParams.noop, exec, coreExec]
  | _ => simp [RelocParams.pair, RelocParams.noop, exec, coreExec]

lemma cellsWritten_succ (P : Program) (s : State) (t : ℕ) :
    cellsWritten P s (t + 1) =
      (writtenCell P s).toFinset ∪ cellsWritten P (step P detTape s) t := by
  ext x
  simp only [cellsWritten, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, hx⟩
    cases i with
    | zero => exact Or.inl hx
    | succ j => exact Or.inr ⟨j, by omega, by rwa [run_succ] at hx⟩
  · rintro (hx | ⟨j, hj, hx⟩)
    · exact ⟨0, by omega, hx⟩
    · exact ⟨j + 1, by omega, by rwa [run_succ]⟩

lemma cellsWritten_zero (P : Program) (s : State) : cellsWritten P s 0 = ∅ := by
  simp [cellsWritten]

lemma cellsWritten_halted {P : Program} {s : State} (h : s.halted = true) (t : ℕ) :
    cellsWritten P s t = ∅ := by
  ext x; simp [cellsWritten, run_of_halted h, writtenCell, h]

/-- The two real steps of one relocated instruction write exactly the shifted virtual cell. -/
lemma cells_pair {p : RelocParams} {F : Frame} {P Q : Program} {ins : Instr} {r v : State}
    (hE : Embeds Q (reloc p P) p.cOff) (hV : Valid p F) (hok : InstrOK F.nR F.nQ ins)
    (hA : Agree p F r v) (hrh : r.halted = false) (hvh : v.halted = false)
    (hpc : r.core.pc = p.cOff + 2 * v.core.pc) (hins : P[v.core.pc]? = some ins) :
    (writtenCell Q r).toFinset ∪ (writtenCell Q (step Q detTape r)).toFinset =
      (writtenCell P v).toFinset.image (fun c => (c.1, F.b + c.2)) := by
  obtain ⟨hf1, hf2⟩ := reloc_fetch hE hins
  obtain ⟨hp1, hp2⟩ := prep_exec p detTape ins r
  rw [stepE hrh (by rw [hpc]; exact hf1)]
  have e1 : writtenCell Q r = writtenCell [(p.pair ins).1] { r with core := { r.core with pc := 0 } } := by
    simp [writtenCell, hrh, hpc, hf1]
  have e2 : writtenCell Q (exec detTape (p.pair ins).1 r) =
      writtenCell [(p.pair ins).2]
        { exec detTape (p.pair ins).1 r with core := { (exec detTape (p.pair ins).1 r).core with pc := 0 } } := by
    simp [writtenCell, hp1, hrh, hp2, hpc, hf2]
  have e3 : writtenCell P v = writtenCell [ins] { v with core := { v.core with pc := 0 } } := by
    simp [writtenCell, hvh, hins]
  rw [e1, e2, e3]
  obtain ⟨⟨rpc, rr, rp, rm⟩, ri, rc, rh, rw⟩ := r
  obtain ⟨⟨vpc, vr, vp, vm⟩, vi, vc, vh, vw⟩ := v
  obtain ⟨hR, hQ, hB0, -, -, -, -, -, -⟩ := hA
  obtain ⟨hbt, hqv⟩ := hV
  simp only at hR hQ hB0 hrh hvh
  subst hrh hvh
  cases ins with
  | core i =>
    cases i with
    | store q i =>
      simp only [InstrOK] at hok
      simp [writtenCell, RelocParams.pair, exec, hQ q hok.1, hB0, add_comm F.b]
    | _ => simp [writtenCell, RelocParams.pair, RelocParams.noop, exec, coreExec]
  | integerStore a b =>
    simp only [InstrOK] at hok
    simp [writtenCell, RelocParams.pair, exec, hQ a hok.1, hB0, add_comm F.b]
  | _ => simp [writtenCell, RelocParams.pair, RelocParams.noop, exec, coreExec]

end T11RelocFAux

open T11RelocFAux DetANN.Thm11 in
/-- `reloc_sim_cells`, plus: the relocated run changes no pointer outside the renamed range and `tmp`, and
no real register outside the renamed range. -/
theorem DetANN.Thm11.reloc_sim_cellsF (p : RelocParams) (F : Frame) (P Q : Program) (X : ℤ)
    (hE : Embeds Q (reloc p P) p.cOff) (hV : Valid p F) (hU : UsesBelow P F.nR F.nQ)
    (hlit : LitBound P X) (hX : 1 ≤ X) (t : ℕ) (Y : ℤ) (r v : State) (hS : Sim p F r v)
    (hB : PBounded Y v) (hXY : X ≤ Y) (hR : Y * 2 ^ t ≤ F.R)
    (hh : (run P v detTape t).halted = true) :
    ∃ t', Agree p F (run Q r detTape t') (run P v detTape t) ∧
      (run Q r detTape t').core.pc = p.exit ∧ (run Q r detTape t').halted = false ∧
      cellsWritten Q r t' = (cellsWritten P v t).image (fun c => (c.1, F.b + c.2)) ∧
      (∀ x, (∀ q < F.nQ, x ≠ p.qoff + q) → x ≠ p.tmp → (run Q r detTape t').core.ptrs x = r.core.ptrs x) ∧
      (∀ x, (∀ i < F.nR, x ≠ p.roff + i) → (run Q r detTape t').core.regs x = r.core.regs x) := by
  have htape : (fun i => detTape (i + F.k)) = detTape := rfl
  induction t generalizing Y r v with
  | zero =>
    simp [run, hS.2.2.1] at hh
  | succ t ih =>
    obtain ⟨hA, hrh, hvh, hpc⟩ := hS
    have hY1 : (1 : ℤ) ≤ Y := hX.trans hXY
    have hYR : Y ≤ F.R := by
      have : Y ≤ Y * 2 ^ (t + 1) := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
      linarith
    have hlive : ¬ Stuck P v.core.pc := by
      intro hst
      have := (run_stuck (ω := detTape) hvh hst (t + 1)).1
      rw [hh] at this; exact Bool.noConfusion this
    obtain ⟨ins, hins⟩ : ∃ ins, P[v.core.pc]? = some ins := by
      cases h : P[v.core.pc]? with
      | none => exact absurd (Or.inl h) hlive
      | some ins => exact ⟨ins, rfl⟩
    have hna : ins ≠ .core .accept := fun e => hlive (Or.inr (Or.inl (e ▸ hins)))
    have hnr : ins ≠ .core .reject := fun e => hlive (Or.inr (Or.inr (e ▸ hins)))
    have hok := hU ins (List.mem_of_getElem? hins)
    obtain ⟨hf1, hf2⟩ := reloc_fetch hE hins
    obtain ⟨hp1, hp2⟩ := prep_exec p detTape ins r
    have hr2 : run Q r detTape 2 = exec detTape (p.pair ins).2 (exec detTape (p.pair ins).1 r) := by
      show step Q detTape (step Q detTape r) = _
      rw [stepE hrh (by rw [hpc]; exact hf1)]
      exact stepE (by rw [hp1, hrh]) (by rw [hp2, hpc]; exact hf2)
    have hv1 : step P detTape v = exec detTape ins v := stepE hvh hins
    have hcells := cells_pair hE hV hok hA hrh hvh hpc hins
    -- real cells over `t' + 2` steps: the pair, then the rest
    have hsplit : ∀ t', cellsWritten Q r (t' + 2) =
        ((writtenCell Q r).toFinset ∪ (writtenCell Q (step Q detTape r)).toFinset) ∪
          cellsWritten Q (run Q r detTape 2) t' := by
      intro t'
      rw [show t' + 2 = (t' + 1) + 1 from rfl, cellsWritten_succ, cellsWritten_succ,
        Finset.union_assoc]
      rfl
    rw [cellsWritten_succ, hv1, Finset.image_union, ← hcells]
    rw [run_succ, hv1] at hh ⊢
    by_cases hhalt : ins = .halt
    · subst hhalt
      obtain ⟨hA', hpc', hrh', hvh'⟩ := sim_halt p F detTape r v hA
      rw [htape] at hA' hvh'
      refine ⟨2, ?_⟩
      rw [hr2, run_of_halted hvh', cellsWritten_halted hvh']
      refine ⟨hA', hpc', hrh'.trans hrh, ?_, (pair_frame p detTape F.nR F.nQ _ hok r).1,
        (pair_frame p detTape F.nR F.nQ _ hok r).2⟩
      rw [Finset.image_empty, Finset.union_empty]
      simpa [cellsWritten_zero] using hsplit 0
    · obtain ⟨hA', hpc', hrh', hvh'⟩ :=
        sim_exec p F detTape ins Y r v hV hok hA hpc hB hYR ⟨hna, hnr, hhalt⟩
      rw [htape] at hA' hpc' hvh'
      have hB' : PBounded (2 * Y) (exec detTape ins v) := by
        rw [← hv1]; exact bounded_step hB (LitBound.mono' hlit hXY) hY1
      obtain ⟨t', ht'A, ht'pc, ht'h, ht'c, ht'P, ht'R⟩ := ih (2 * Y) _ _
        ⟨hA', hrh'.trans hrh, hvh'.trans hvh, hpc'⟩ hB' (by linarith)
        (by rw [pow_succ] at hR; linarith) hh
      refine ⟨t' + 2, ?_⟩
      rw [run_add, hsplit, hr2, ht'c]
      exact ⟨ht'A, ht'pc, ht'h, rfl, fun x hx ht => by
        rw [ht'P x hx ht]; exact (pair_frame p detTape F.nR F.nQ _ hok r).1 x hx ht, fun x hx => by
        rw [ht'R x hx]; exact (pair_frame p detTape F.nR F.nQ _ hok r).2 x hx⟩

-- ===== T11_PreR =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP DetANN.Supplement.Thm32

section Input

variable {m N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin m)) (δ : ℝ)

lemma inp_im_out (z : ℤ) (h0 : z ≠ 0) (h1 : z ≠ 1) : (inputState Y δ).integerMemory z = 0 := by
  simp only [inputState, PNormReg.initState]
  split_ifs with hz
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = ((j + 2 : ℕ) : ℤ) := ⟨(z - 2).toNat, by omega⟩
    rw [Int.toNat_natCast]; simp
  · rfl

lemma inp_bounded (X : ℤ) (hN : (N : ℤ) ≤ X) (hm : (m : ℤ) ≤ X) : PBounded X (inputState Y δ) := by
  have h0 : (0 : ℤ) ≤ X := le_trans (by positivity) hN
  refine ⟨fun q => by simp [inputState, PNormReg.initState, h0], fun z => ?_⟩
  by_cases e0 : z = 0
  · subst e0; rw [inp_im0]; simpa using hN
  by_cases e1 : z = 1
  · subst e1; rw [inp_im1]; simpa using hm
  rw [inp_im_out Y δ z e0 e1]; simpa using h0

end Input

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_Reloc =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN

/-- The frame of a relocated run started from `r` with base `b` and radius `R`. -/
def virtFrame (nR nQ : ℕ) (b R : ℤ) (r : State) : Frame :=
  ⟨nR, nQ, b, R, r.cursor, r.work, r.core.mem, r.integerMemory⟩

end DetANN.Thm11

-- ===== T11_Work =====
namespace DetANN.Thm11

open PNormReg

lemma step_work (P : Program) (ω : ℕ → Bool) (s : State) (h : s.halted = false) :
    (step P ω s).work = s.work + 1 := by
  unfold step
  rw [if_neg (by simp [h])]
  split <;> rfl

lemma step_halted_of (P : Program) (ω : ℕ → Bool) (s : State) (h : s.halted = true) : step P ω s = s := by
  unfold step; rw [if_pos h]

lemma run_succ' (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = step P ω (run P s ω t) := by
  simp only [run, Function.iterate_succ_apply']

lemma run_work (P : Program) (s : State) (ω : ℕ → Bool) :
    ∀ t, (run P s ω t).halted = false → (run P s ω t).work = s.work + t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    rw [run_succ'] at h ⊢
    have ht : (run P s ω t).halted = false := by
      cases e : (run P s ω t).halted
      · rfl
      · rw [step_halted_of P ω _ e, e] at h; exact absurd h (by decide)
    rw [step_work P ω _ ht, ih ht]; ring

end DetANN.Thm11

-- ===== T11_PreEv =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

lemma lt_two_pow_TE (L k : ℕ) : L * 2 ^ k < 2 ^ TE L k := by
  have h1 : L * 2 ^ k ≤ TE L k := by
    unfold TE
    have : L * 2 ^ k ≤ L * 2 ^ k * (1 + k) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact lt_of_le_of_lt h1 Nat.lt_two_pow_self

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_QryHead =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP
  DetANN.Supplement.Thm32

lemma qs_mem_q {d : ℕ} (s : State) (q : EuclideanSpace ℝ (Fin d)) (c : ℕ) (hc : c < d) :
    (queryState d s q).core.mem (-1 - c) = q ⟨c, hc⟩ := by
  simp only [queryState]
  rw [dif_pos ⟨by omega, by rw [show (-1 : ℤ) - (-1 - (c : ℤ)) = c by ring]; simpa using hc⟩]
  exact congrArg (fun i : Fin d => q i) (Fin.ext (by simp [show (-1 : ℤ) - (-1 - (c : ℤ)) = c by ring]))

lemma qs_mem_far {d : ℕ} (s : State) (q : EuclideanSpace ℝ (Fin d)) (z : ℤ) (hz : 0 ≤ z) :
    (queryState d s q).core.mem z = s.core.mem z := by
  simp only [queryState]; rw [dif_neg (fun h => by omega)]

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_Zero =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN

lemma zeroRegs_get_const (roff qoff nR nQ j : ℕ) (hj : j < nR) :
    (zeroRegs roff qoff nR nQ)[j]? = some (Instr.core (.const (roff + j) (0 : ℝ))) := by
  unfold zeroRegs
  rw [List.getElem?_append_left (by simpa using hj)]
  simp [hj]

lemma zeroRegs_get_pset (roff qoff nR nQ j : ℕ) (hj : j < nQ) :
    (zeroRegs roff qoff nR nQ)[nR + j]? = some (Instr.core (.pset (qoff + j) 0)) := by
  unfold zeroRegs
  rw [List.getElem?_append_right (by simp)]
  simp [hj]

/-- **The `zeroRegs` block**, embedded at `off`. -/
lemma zeroRegs_run (Q : Program) (roff qoff nR nQ off : ℕ) (hE : Embeds Q (zeroRegs roff qoff nR nQ) off)
    (s : State) (hpc : s.core.pc = off) (hh : s.halted = false) :
    (run Q s detTape (nR + nQ)).core.pc = off + nR + nQ ∧ (run Q s detTape (nR + nQ)).halted = false ∧
      (run Q s detTape (nR + nQ)).work = s.work + (nR + nQ) ∧
      (∀ i < nR, (run Q s detTape (nR + nQ)).core.regs (roff + i) = 0) ∧
      (∀ i < nQ, (run Q s detTape (nR + nQ)).core.ptrs (qoff + i) = 0) ∧
      (∀ x, (∀ i < nR, x ≠ roff + i) → (run Q s detTape (nR + nQ)).core.regs x = s.core.regs x) ∧
      (∀ x, (∀ i < nQ, x ≠ qoff + i) → (run Q s detTape (nR + nQ)).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape (nR + nQ)).core.mem = s.core.mem ∧
      (run Q s detTape (nR + nQ)).integerMemory = s.integerMemory := by
  -- the constants
  have A : ∀ j, j ≤ nR → (run Q s detTape j).core.pc = off + j ∧ (run Q s detTape j).halted = false ∧
      (run Q s detTape j).work = s.work + j ∧ (∀ i < j, (run Q s detTape j).core.regs (roff + i) = 0) ∧
      (∀ x, (∀ i < j, x ≠ roff + i) → (run Q s detTape j).core.regs x = s.core.regs x) ∧
      (run Q s detTape j).core.ptrs = s.core.ptrs ∧ (run Q s detTape j).core.mem = s.core.mem ∧
      (run Q s detTape j).integerMemory = s.integerMemory := by
    intro j
    induction j with
    | zero => intro _; exact ⟨by simp [run, hpc], hh, by simp [run], fun i h => absurd h (by omega),
        fun x _ => rfl, rfl, rfl, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih (by omega)
      have hf : Q[(run Q s detTape j).core.pc]? = some (Instr.core (.const (roff + j) (0 : ℝ))) := by
        rw [a1]; exact hE j _ (zeroRegs_get_const roff qoff nR nQ j (by omega))
      rw [run_succ', step_eq_exec Q detTape _ _ a2 hf]
      refine ⟨by simp [exec, coreExec, a1]; ring, by simp [exec, a2], by simp [exec, a3]; ring,
        fun i hi => ?_, fun x hx => ?_, by simp [exec, coreExec, a6], by simp [exec, coreExec, a7],
        by simp [exec, a8]⟩
      · simp only [exec, coreExec, Function.update_apply]
        split_ifs with h
        · rfl
        · exact a4 i (by omega)
      · simp only [exec, coreExec, Function.update_apply]
        rw [if_neg (hx j (by omega))]
        exact a5 x (fun i hi => hx i (by omega))
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := A nR le_rfl
  -- the pointers
  have B : ∀ j, j ≤ nQ → (run Q s detTape (nR + j)).core.pc = off + nR + j ∧
      (run Q s detTape (nR + j)).halted = false ∧ (run Q s detTape (nR + j)).work = s.work + (nR + j) ∧
      (∀ i < nR, (run Q s detTape (nR + j)).core.regs (roff + i) = 0) ∧
      (∀ x, (∀ i < nR, x ≠ roff + i) → (run Q s detTape (nR + j)).core.regs x = s.core.regs x) ∧
      (∀ i < j, (run Q s detTape (nR + j)).core.ptrs (qoff + i) = 0) ∧
      (∀ x, (∀ i < j, x ≠ qoff + i) → (run Q s detTape (nR + j)).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape (nR + j)).core.mem = s.core.mem ∧
      (run Q s detTape (nR + j)).integerMemory = s.integerMemory := by
    intro j
    induction j with
    | zero => intro _; exact ⟨by simpa using b1, b2, by simpa using b3, b4, b5, fun i h => absurd h (by omega),
        fun x _ => by rw [add_zero, b6], b7, b8⟩
    | succ j ih =>
      intro hj
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ih (by omega)
      have hf : Q[(run Q s detTape (nR + j)).core.pc]? = some (Instr.core (.pset (qoff + j) 0)) := by
        rw [a1, add_assoc]; exact hE (nR + j) _ (zeroRegs_get_pset roff qoff nR nQ j (by omega))
      rw [show nR + (j + 1) = (nR + j) + 1 by ring, run_succ', step_eq_exec Q detTape _ _ a2 hf]
      refine ⟨by simp [exec, coreExec, a1]; ring, by simp [exec, a2], by simp [exec, a3]; ring,
        fun i hi => by simp [exec, coreExec, a4 i hi], fun x hx => by simp [exec, coreExec, a5 x hx],
        fun i hi => ?_, fun x hx => ?_, by simp [exec, coreExec, a8], by simp [exec, a9]⟩
      · simp only [exec, coreExec, Function.update_apply]
        split_ifs with h
        · rfl
        · exact a6 i (by omega)
      · simp only [exec, coreExec, Function.update_apply]
        rw [if_neg (hx j (by omega))]
        exact a7 x (fun i hi => hx i (by omega))
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := B nQ le_rfl
  exact ⟨c1, c2, c3, c4, c6, c5, c7, c8, c9⟩

end DetANN.Thm11

-- ===== T11_PreD =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

lemma step_work_le (P : Program) (ω : ℕ → Bool) (s : State) : (step P ω s).work ≤ s.work + 1 := by
  cases h : s.halted
  · rw [step_work P ω s h]
  · rw [step_halted_of P ω s h]; omega

lemma work_le (P : Program) (s : State) (ω : ℕ → Bool) : ∀ t, (run P s ω t).work ≤ s.work + t := by
  intro t
  induction t with
  | zero => simp [run]
  | succ t ih => rw [run_succ']; have := step_work_le P ω (run P s ω t); omega

/-- **A relocated run from a given virtual state** that agrees with the window of `r`. -/
lemma reloc_from (p : RelocParams) (P Q : Program) (nR nQ : ℕ) (X Y R : ℤ) (t : ℕ) (r v : State)
    (hE : Embeds Q (reloc p P) p.cOff) (hb : p.base ≠ p.tmp)
    (hq : ∀ q < nQ, p.qoff + q ≠ p.base ∧ p.qoff + q ≠ p.tmp)
    (hU : UsesBelow P nR nQ) (hlit : LitBound P X) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hpc : r.core.pc = p.cOff) (hh : r.halted = false) (hvpc : v.core.pc = 0) (hvh : v.halted = false)
    (hvw : v.work = 0) (hvc : v.cursor = 0)
    (hreg : ∀ i < nR, r.core.regs (p.roff + i) = v.core.regs i)
    (hptr : ∀ q < nQ, r.core.ptrs (p.qoff + q) = v.core.ptrs q)
    (hmem : ∀ z, |z| ≤ R → r.core.mem (r.core.ptrs p.base + z) = v.core.mem z)
    (him : ∀ z, |z| ≤ R → r.integerMemory (r.core.ptrs p.base + z) = v.integerMemory z)
    (hB : PBounded Y v) (hR : Y * 2 ^ t ≤ R) (hht : (run P v detTape t).halted = true) :
    ∃ t', Agree p (virtFrame nR nQ (r.core.ptrs p.base) R r) (run Q r detTape t') (run P v detTape t) ∧
      (run Q r detTape t').core.pc = p.exit ∧ (run Q r detTape t').halted = false ∧
      cellsWritten Q r t' = (cellsWritten P v t).image (fun c => (c.1, r.core.ptrs p.base + c.2)) ∧
      (∀ x, (∀ q < nQ, x ≠ p.qoff + q) → x ≠ p.tmp → (run Q r detTape t').core.ptrs x = r.core.ptrs x) ∧
      (∀ x, (∀ i < nR, x ≠ p.roff + i) → (run Q r detTape t').core.regs x = r.core.regs x) := by
  have hS : Sim p (virtFrame nR nQ (r.core.ptrs p.base) R r) r v :=
    ⟨⟨hreg, hptr, rfl, hmem, him, fun y _ => rfl, fun y _ => rfl, by simp [virtFrame, hvc],
      by simp [virtFrame, hvw]⟩, hh, hvh, by rw [hpc, hvpc]; ring⟩
  exact reloc_sim_cellsF _ _ _ _ X hE ⟨hb, hq⟩ hU hlit hX t Y r v hS hB hXY hR hht

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_QryInner =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

/-- **One inner run** at `A`: zero the renamed registers, run the relocated inner program in the window
around `b`, return to `ex`. -/
lemma inner_run_at (A ex : ℕ) (Pre₃ : Program) (n3 X3 : ℕ) (hU : UsesBelow Pre₃ n3 n3) (hlit : LitBound Pre₃ X3) (hX : 1 ≤ X3)
    (Q : Program) (hEz : Embeds Q (zeroRegs 300 300 n3 n3) A)
    (hEi : Embeds Q (reloc ⟨A + 2 * n3, 300, 300, 59, 62, ex⟩ Pre₃) (A + 2 * n3))
    (V : State) (hVpc : V.core.pc = 0) (hVh : V.halted = false) (hVw : V.work = 0) (hVc : V.cursor = 0)
    (hVr : ∀ i, V.core.regs i = 0) (hVp : ∀ q, V.core.ptrs q = 0)
    (Y R : ℤ) (hB : PBounded Y V) (hXY : (X3 : ℤ) ≤ Y) (t : ℕ) (hR : Y * 2 ^ t ≤ R)
    (hht : (run Pre₃ V detTape t).halted = true)
    (r : State) (b : ℤ) (hpc : r.core.pc = A) (hh : r.halted = false) (h59 : r.core.ptrs 59 = b)
    (hmem : ∀ z, |z| ≤ R → r.core.mem (b + z) = V.core.mem z)
    (him : ∀ z, |z| ≤ R → r.integerMemory (b + z) = V.integerMemory z) :
    ∃ t', t' ≤ 2 * n3 + 2 * t ∧ (run Q r detTape t').core.pc = ex ∧ (run Q r detTape t').halted = false ∧
      (run Q r detTape t').work = r.work + t' ∧
      (∀ z, |z| ≤ R → (run Q r detTape t').core.mem (b + z) = (run Pre₃ V detTape t).core.mem z ∧
        (run Q r detTape t').integerMemory (b + z) = (run Pre₃ V detTape t).integerMemory z) ∧
      (∀ y, R < |y - b| → (run Q r detTape t').core.mem y = r.core.mem y ∧
        (run Q r detTape t').integerMemory y = r.integerMemory y) ∧
      (∀ x, (∀ q < n3, x ≠ 300 + q) → x ≠ 62 → (run Q r detTape t').core.ptrs x = r.core.ptrs x) ∧
      (∀ x, x < 300 → (run Q r detTape t').core.regs x = r.core.regs x) ∧
      (∀ q < n3, (run Q r detTape t').core.ptrs (300 + q) = (run Pre₃ V detTape t).core.ptrs q) := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := zeroRegs_run Q 300 300 n3 n3 A hEz r hpc hh
  set r1 := run Q r detTape (n3 + n3) with hr1
  have e59 : r1.core.ptrs 59 = b := by rw [z7 59 (fun i _ => by omega), h59]
  have hb' : r1.core.ptrs (RelocParams.base ⟨A + 2 * n3, 300, 300, 59, 62, ex⟩) = b := e59
  obtain ⟨t2, hA, f1, f2, -, fP, fR⟩ := reloc_from ⟨A + 2 * n3, 300, 300, 59, 62, ex⟩ Pre₃ Q n3 n3 X3 Y R t
    r1 V hEi (by show (59 : ℕ) ≠ 62; decide) (fun q _ => ⟨by show 300 + q ≠ 59; omega, by show 300 + q ≠ 62; omega⟩) hU hlit
    (by exact_mod_cast hX) hXY (by rw [z1]; show A + n3 + n3 = A + 2 * n3; ring) z2 hVpc hVh hVw hVc
    (fun i hi => by rw [z4 i hi, hVr]) (fun q hq => by rw [z5 q hq, hVp])
    (fun z hz => by rw [hb', z8]; exact hmem z hz) (fun z hz => by rw [hb', z9]; exact him z hz) hB hR hht
  rw [hb'] at hA
  obtain ⟨-, aQ, -, aM, aI, aMo, aIo, -, aW⟩ := hA
  simp only [virtFrame] at aM aI aMo aIo aW
  have hw2 := run_work Q r1 detTape t2 f2
  have hwv := work_le Pre₃ V detTape t
  rw [hVw] at hwv
  refine ⟨(n3 + n3) + t2, by omega, ?_⟩
  rw [run_add, ← hr1]
  refine ⟨f1, f2, by rw [hw2, z3]; ring, fun z hz => ⟨aM z hz, aI z hz⟩,
    fun y hy => ⟨by rw [aMo y hy, z8], by rw [aIo y hy, z9]⟩,
    fun x hx h62 => by rw [fP x (fun q hq => hx q hq) h62, z7 x (fun i hi => hx i hi)],
    fun x hx => by rw [fR x (fun i _ => by show x ≠ 300 + i; omega), z6 x (fun i _ => by omega)],
    fun q hq => aQ q hq⟩

end DetANN.Thm11

-- ===== T11_UsesFrame =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

lemma exec_ptrs_out {nR nQ : ℕ} (ins : Instr) (h : InstrOK nR nQ ins) (q : ℕ) (hq : nQ ≤ q) (ω : ℕ → Bool)
    (s : State) : (exec ω ins s).core.ptrs q = s.core.ptrs q := by
  cases ins with
  | core i =>
    cases i <;> simp only [InstrOK] at h <;> simp only [exec, coreExec] <;> (try split_ifs) <;>
      simp [Function.update_apply] <;> omega
  | _ => simp only [InstrOK] at h; simp only [exec] <;> (try split_ifs) <;> simp [Function.update_apply] <;> omega

lemma run_ptrs_out {P : Program} {nR nQ : ℕ} (hU : UsesBelow P nR nQ) (q : ℕ) (hq : nQ ≤ q) (s : State) :
    ∀ t, (run P s detTape t).core.ptrs q = s.core.ptrs q := by
  intro t
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run_succ']
    set r := run P s detTape t
    by_cases hh : r.halted = true
    · simp [step, hh, ih]
    · have hh' : r.halted = false := by simpa using hh
      cases hf : P[r.core.pc]? with
      | none => simp [step, hh', hf, ih]
      | some ins =>
        rw [DetANN.HPIM.QP.step_eq_exec P detTape r ins hh' hf]
        rw [exec_ptrs_out ins (hU ins (List.mem_of_getElem? hf)) q hq, ih]

end DetANN.Thm11

-- ===== T11_QryWin =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0)

include hE

/-- The comparison (pc 239 → 248), all three outcomes. `D` is in register 18, the best value in 22. -/
lemma qcmp_all (s : State) (hpc : s.core.pc = 239) (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0)
    (h1 : s.core.ptrs 1 = 1) (hr1 : s.core.regs 1 = 0) :
    ∃ u, u ≤ 5 ∧ (run Q s detTape u).core.pc = 248 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (∀ x', x' ≠ 63 → x' ≠ 64 → (run Q s detTape u).core.ptrs x' = s.core.ptrs x') ∧
      (∀ x', x' ≠ 8 → x' ≠ 22 → (run Q s detTape u).core.regs x' = s.core.regs x') ∧
      (run Q s detTape u).core.mem = s.core.mem ∧ (run Q s detTape u).integerMemory = s.integerMemory ∧
      (0 < s.core.ptrs 63 → (run Q s detTape u).core.ptrs 63 = 0 ∧
        (run Q s detTape u).core.ptrs 64 = s.core.ptrs 19 ∧ (run Q s detTape u).core.regs 22 = s.core.regs 18) ∧
      (s.core.ptrs 63 ≤ 0 → (run Q s detTape u).core.ptrs 63 = s.core.ptrs 63 ∧
        (s.core.regs 22 - s.core.regs 18 ≤ 0 →
          (run Q s detTape u).core.ptrs 64 = s.core.ptrs 64 ∧ (run Q s detTape u).core.regs 22 = s.core.regs 22) ∧
        (¬ (s.core.regs 22 - s.core.regs 18 ≤ 0) →
          (run Q s detTape u).core.ptrs 64 = s.core.ptrs 19 ∧ (run Q s detTape u).core.regs 22 = s.core.regs 18)) := by
  by_cases hf : 0 < s.core.ptrs 63
  · obtain ⟨a1, a2, a63, a64, aP, a22, aR, aM, aI, aW, -⟩ := qdd_first Q c0 Cb K Cp X3 hE s hpc hh h0 h1 hf
    exact ⟨5, le_rfl, a1, a2, aW, aP, fun x' _ h22 => aR x' h22, aM, aI,
      fun _ => ⟨a63, a64, by rw [a22, hr1, add_zero]⟩, fun h => absurd hf (not_lt.2 h)⟩
  · have hf' : s.core.ptrs 63 ≤ 0 := not_lt.1 hf
    by_cases hc : s.core.regs 22 - s.core.regs 18 ≤ 0
    · obtain ⟨a1, a2, aP, -, aR, aM, aI, aW, -⟩ := qcmp_keep Q c0 Cb K Cp X3 hE s hpc hh h0 h1 hf' hc
      refine ⟨3, by norm_num, a1, a2, aW, fun x' _ _ => by rw [aP], fun x' h8 _ => aR x' h8, aM, aI,
        fun h => absurd h hf, fun _ => ⟨by rw [aP], fun _ => ⟨by rw [aP], aR 22 (by norm_num)⟩, fun h => absurd hc h⟩⟩
    · obtain ⟨a1, a2, a64, aP, -, a22, aR, aM, aI, aW, -⟩ := qcmp_new Q c0 Cb K Cp X3 hE s hpc hh h0 h1 hf' hc
      refine ⟨5, le_rfl, a1, a2, aW, fun x' _ h64 => aP x' h64, aR, aM, aI, fun h => absurd h hf,
        fun _ => ⟨aP 63 (by norm_num), fun h => absurd h hc, fun _ => ⟨a64, by rw [a22, hr1, add_zero]⟩⟩⟩

lemma qv_body (Qry₃ : Program) (n3 : ℕ) (hU : UsesBelow Qry₃ n3 n3) (hlit : LitBound Qry₃ X3) (hX : 1 ≤ X3)
    (hEz : Embeds Q (zeroRegs 300 300 n3 n3) 255)
    (hEi : Embeds Q (reloc ⟨255 + 2 * n3, 300, 300, 59, 62, 223⟩ Qry₃) (255 + 2 * n3))
    (n d dp W16 L v : ℕ) (hL : 0 < L) (hv : v < dp) (wp0 wLB bT rbB bv R3 Y : ℤ)
    (J : ℕ → ℕ) (hJ : ∀ w : ℕ, w < W16 → J w < dp) (y : ℕ → ℕ → ℝ)
    (hsep : bT + ((dp * L : ℕ) : ℤ) < bv - ((W16 * L : ℕ) : ℤ)) (hm : ((W16 * L : ℕ) : ℤ) ≤ R3)
    (V0 : State) (q' : EuclideanSpace ℝ (Fin (W16 * L)))
    (hq' : ∀ c : Fin (W16 * L), q' c = y (J ((c : ℕ) / L)) ((c : ℕ) % L))
    (t : ℕ) (hB : PBounded Y (queryState (W16 * L) V0 q')) (hXY : (X3 : ℤ) ≤ Y) (hR : Y * 2 ^ t ≤ R3)
    (hht : (run Qry₃ (queryState (W16 * L) V0 q') detTape t).halted = true)
    (x : ℕ) (hx : (run Qry₃ (queryState (W16 * L) V0 q') detTape t).core.ptrs 0 = x) (hxn : x < n)
    (P : ℕ → ℕ → ℝ) (qv : ℕ → ℝ)
    (hfp : ∀ i : ℕ, i < n → ∀ c : ℕ, c < d → R3 < |(1 + (i : ℤ) * d + c) - bv|)
    (hfq : ∀ c : ℕ, c < d → R3 < |(-1 - (c : ℤ)) - bv|)
    (hfr : ∀ i : ℕ, i < n → R3 < |(rbB + i) - bv|)
    (s : State) (hpc : s.core.pc = 202) (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0)
    (h1 : s.core.ptrs 1 = 1) (h4 : s.core.ptrs 4 = d) (h5 : s.core.ptrs 5 = dp) (h8 : s.core.ptrs 8 = W16)
    (h15 : s.core.ptrs 15 = rbB) (h23 : s.core.ptrs 23 = v) (h37 : s.core.ptrs 37 = wp0)
    (h40 : s.core.ptrs 40 = wLB) (h46 : s.core.ptrs 46 = bT) (h51 : s.core.ptrs 51 = L)
    (h59 : s.core.ptrs 59 = bv) (h300 : n3 = 0 → s.core.ptrs 300 = 0) (hr1 : s.core.regs 1 = 0)
    (hW : ∀ w : ℕ, w < W16 → s.integerMemory (wp0 + w) = J w)
    (hLT : ∀ j : ℕ, j < dp → s.integerMemory (wLB + j) = (j : ℤ) * L)
    (hy : ∀ j : ℕ, j < dp → ∀ l : ℕ, l < L → s.core.mem (bT + ((j * L + l : ℕ) : ℤ)) = y j l)
    (hrows : ∀ i : ℕ, i < n → s.integerMemory (rbB + i) = 1 + (i : ℤ) * d)
    (hpts : ∀ i : ℕ, i < n → ∀ c : ℕ, c < d → s.core.mem (1 + (i : ℤ) * d + c) = P i c)
    (hqv : ∀ c : ℕ, c < d → s.core.mem (-1 - c) = qv c)
    (hwin : ∀ z, |z| ≤ R3 → s.core.mem (bv + z) = V0.core.mem z ∧ s.integerMemory (bv + z) = V0.integerMemory z) :
    ∃ u, u ≤ W16 * (7 * L + 10) + 2 * n3 + 2 * t + 11 * d + 23 ∧
      (run Q s detTape u).core.pc = 202 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 23 = v + 1 ∧ (run Q s detTape u).core.ptrs 37 = wp0 + W16 ∧
      (run Q s detTape u).core.ptrs 59 = bv + s.core.ptrs 58 ∧
      (∀ z, R3 < |z - bv| → (run Q s detTape u).core.mem z = s.core.mem z ∧
        (run Q s detTape u).integerMemory z = s.integerMemory z) ∧
      (∀ x', x' < 300 → x' ≠ 19 → x' ≠ 20 → x' ≠ 23 → x' ≠ 33 → x' ≠ 37 → x' ≠ 38 → x' ≠ 48 → x' ≠ 49 →
        x' ≠ 59 → x' ≠ 61 → x' ≠ 62 → x' ≠ 63 → x' ≠ 64 → (run Q s detTape u).core.ptrs x' = s.core.ptrs x') ∧
      (n3 = 0 → (run Q s detTape u).core.ptrs 300 = 0) ∧
      (∀ x', x' < 300 → x' ≠ 8 → x' ≠ 12 → x' ≠ 15 → x' ≠ 18 → x' ≠ 22 →
        (run Q s detTape u).core.regs x' = s.core.regs x') ∧
      (0 < s.core.ptrs 63 → (run Q s detTape u).core.ptrs 63 = 0 ∧ (run Q s detTape u).core.ptrs 64 = x ∧
        (run Q s detTape u).core.regs 22 = ∑ c ∈ Finset.range d, (P x c - qv c) * (P x c - qv c)) ∧
      (s.core.ptrs 63 ≤ 0 → (run Q s detTape u).core.ptrs 63 = s.core.ptrs 63 ∧
        (s.core.regs 22 - ∑ c ∈ Finset.range d, (P x c - qv c) * (P x c - qv c) ≤ 0 →
          (run Q s detTape u).core.ptrs 64 = s.core.ptrs 64 ∧ (run Q s detTape u).core.regs 22 = s.core.regs 22) ∧
        (¬ (s.core.regs 22 - ∑ c ∈ Finset.range d, (P x c - qv c) * (P x c - qv c) ≤ 0) →
          (run Q s detTape u).core.ptrs 64 = x ∧
          (run Q s detTape u).core.regs 22 = ∑ c ∈ Finset.range d, (P x c - qv c) * (P x c - qv c))) := by
  set V := queryState (W16 * L) V0 q' with hV
  -- head
  obtain ⟨a1, a2, a38, a49, aP, aR, aM, aI, aW, -⟩ := qv_head Q c0 Cb K Cp X3 hE s hpc hh h0 h1
    (by rw [h23, h5]; exact_mod_cast hv)
  set s1 := run Q s detTape 4 with hs1
  have q1 : ∀ x', x' ≠ 38 → x' ≠ 49 → s1.core.ptrs x' = s.core.ptrs x' := aP
  -- the query cells of `W_v`
  obtain ⟨u2, hu2, b1, b2, b3, bM, bO, bI, b37, bP, bR⟩ := qw_loop Q c0 Cb K Cp X3 hE W16 L dp wp0 wLB bT bv J hJ y hsep
    s1 a1 a2 (by rw [q1 0 (by norm_num) (by norm_num), h0]) (by rw [q1 1 (by norm_num) (by norm_num), h1])
    (by rw [q1 8 (by norm_num) (by norm_num), h8]) (by rw [q1 37 (by norm_num) (by norm_num), h37]) a38
    (by rw [q1 40 (by norm_num) (by norm_num), h40]) (by rw [q1 46 (by norm_num) (by norm_num), h46])
    (by rw [a49, h59]) (by rw [q1 51 (by norm_num) (by norm_num), h51])
    (fun w hw => by rw [aI]; exact hW w hw) (fun j hj => by rw [aI]; exact hLT j hj)
    (fun j hj l hl => by rw [aM]; exact hy j hj l hl)
  set s2 := run Q s1 detTape u2 with hs2
  have q2 : ∀ x', x' ≠ 20 → x' ≠ 33 → x' ≠ 37 → x' ≠ 38 → x' ≠ 48 → x' ≠ 49 → x' ≠ 61 →
      s2.core.ptrs x' = s1.core.ptrs x' := bP
  have e59 : s2.core.ptrs 59 = bv := by
    rw [q2 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      q1 59 (by norm_num) (by norm_num), h59]
  -- the window holds `V`
  have hmem : ∀ z, |z| ≤ R3 → s2.core.mem (bv + z) = V.core.mem z := by
    intro z hz
    by_cases hq : z < 0 ∧ (-1 - z).toNat < W16 * L
    · obtain ⟨hz0, hc⟩ := hq
      set c := (-1 - z).toNat with hcdef
      have hzc : z = -1 - (c : ℤ) := by rw [hcdef, Int.toNat_of_nonneg (by omega)]; ring
      have hcw : c / L < W16 := by
        rw [Nat.div_lt_iff_lt_mul hL]; exact hc
      have hcl : c % L < L := Nat.mod_lt _ hL
      have hdec : (c / L) * L + c % L = c := by rw [mul_comm]; exact Nat.div_add_mod c L
      have := bM (c / L) hcw (c % L) hcl
      rw [hdec] at this
      rw [hzc, show bv + (-1 - (c : ℤ)) = bv - 1 - (c : ℤ) by ring, this]
      simp only [hV, queryState]
      rw [dif_pos ⟨by omega, by rw [show -1 - (-1 - (c : ℤ)) = (c : ℤ) by ring]; simpa using hc⟩]
      rw [hq' ⟨_, _⟩]
      simp [show -1 - (-1 - (c : ℤ)) = (c : ℤ) by ring]
    · rw [bO _ (fun c hc h => hq ⟨by omega, by
          have : -1 - z = (c : ℤ) := by omega
          rw [this]; simpa using hc⟩), aM, (hwin z hz).1]
      simp only [hV, queryState]
      rw [dif_neg hq]
  have him : ∀ z, |z| ≤ R3 → s2.integerMemory (bv + z) = V.integerMemory z := by
    intro z hz; rw [bI, aI, (hwin z hz).2]; rfl
  -- the inner query
  obtain ⟨u3, hu3, c1, c2, c3, cWin, cO, cP, cR, cQ⟩ := inner_run_at 255 223 Qry₃ n3 X3 hU hlit hX Q hEz hEi V
    rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) Y R3 hB hXY t hR hht s2 bv b1 b2 e59 hmem him
  set s3 := run Q s2 detTape u3 with hs3
  have q3 : ∀ x', (∀ q < n3, x' ≠ 300 + q) → x' ≠ 62 → s3.core.ptrs x' = s2.core.ptrs x' := cP
  have hx3 : s3.core.ptrs 300 = x := by
    rcases Nat.eq_zero_or_pos n3 with h3 | h3
    · rw [q3 300 (fun q hq => by omega) (by norm_num),
        q2 300 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        q1 300 (by norm_num) (by norm_num), h300 h3, ← hx]
      subst h3
      rw [run_ptrs_out hU 0 le_rfl]; rfl
    · rw [show (300 : ℕ) = 300 + 0 from rfl, cQ 0 h3, hx]
  -- far cells keep their values through the inner run and the writes
  have far2 : ∀ z, R3 < |z - bv| → s2.core.mem z = s.core.mem z ∧ s2.integerMemory z = s.integerMemory z := by
    intro z hz
    refine ⟨by rw [bO z (fun c hc h => by
      have : ((c : ℕ) : ℤ) < ((W16 * L : ℕ) : ℤ) := by exact_mod_cast hc
      rw [h, show bv - 1 - (c : ℤ) - bv = -(1 + c) by ring, abs_neg, abs_of_nonneg (by positivity)] at hz
      linarith), aM], by rw [bI, aI]⟩
  have far3 : ∀ z, R3 < |z - bv| → s3.core.mem z = s.core.mem z ∧ s3.integerMemory z = s.integerMemory z := by
    intro z hz
    obtain ⟨o1, o2⟩ := cO z hz
    exact ⟨o1.trans (far2 z hz).1, o2.trans (far2 z hz).2⟩
  -- the candidate
  have hrow : s3.integerMemory (s3.core.ptrs 15 + s3.core.ptrs 300) = 1 + (x : ℤ) * d := by
    rw [hx3, q3 15 (fun q _ => by omega) (by norm_num),
      q2 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      q1 15 (by norm_num) (by norm_num), h15, (far3 _ (hfr x hxn)).2]
    exact hrows x hxn
  have q3a : ∀ x', x' < 300 → x' ≠ 62 → s3.core.ptrs x' = s2.core.ptrs x' := fun x' hx' h62 =>
    q3 x' (fun q _ => by omega) h62
  obtain ⟨d1, d2, d19, d20, d38, d48, dP, d18, dR, dM, dI, dW, -⟩ := retq Q c0 Cb K Cp X3 hE (1 + (x : ℤ) * d) s3 c1 c2
    (by rw [q3a 0 (by norm_num) (by norm_num), q2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), q1 0 (by norm_num) (by norm_num), h0])
    (by rw [q3a 1 (by norm_num) (by norm_num), q2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), q1 1 (by norm_num) (by norm_num), h1])
    hrow
  set s4 := run Q s3 detTape 5 with hs4
  have q4 : ∀ x', x' ≠ 19 → x' ≠ 20 → x' ≠ 38 → x' ≠ 48 → s4.core.ptrs x' = s3.core.ptrs x' := dP
  -- back-chains for pointers and registers below 300
  have Pch : ∀ x', x' < 300 → x' ≠ 19 → x' ≠ 20 → x' ≠ 33 → x' ≠ 37 → x' ≠ 38 → x' ≠ 48 → x' ≠ 49 → x' ≠ 61 →
      x' ≠ 62 → s4.core.ptrs x' = s.core.ptrs x' := by
    intro x' h300' h19 h20 h33 h37 h38 h48 h49 h61 h62
    rw [q4 x' h19 h20 h38 h48, q3a x' h300' h62, q2 x' h20 h33 h37 h38 h48 h49 h61, q1 x' h38 h49]
  have Rch : ∀ x', x' < 300 → x' ≠ 12 → x' ≠ 18 → s4.core.regs x' = s.core.regs x' := by
    intro x' h300' h12 h18
    rw [dR x' h18, cR x' h300', bR x' h12, aR]
  -- the distance
  obtain ⟨u5, hu5, e1, e2, e3, e18, eM, eI, eP, eR⟩ := qd_loop Q c0 Cb K Cp X3 hE d (1 + (x : ℤ) * d) (P x) qv s4 d1 d2
    (by rw [Pch 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h0])
    (by rw [Pch 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h1])
    (by rw [Pch 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h4])
    d38 d48 d18
    (fun c hc => by rw [dM, (far3 _ (hfp x hxn c hc)).1]; exact hpts x hxn c hc)
    (fun c hc => by rw [dM, (far3 _ (hfq c hc)).1]; exact hqv c hc)
  set s5 := run Q s4 detTape u5 with hs5
  have P5 : ∀ x', x' ≠ 20 → x' ≠ 38 → s5.core.ptrs x' = s4.core.ptrs x' := eP
  have h63 : s5.core.ptrs 63 = s.core.ptrs 63 := by
    rw [P5 63 (by norm_num) (by norm_num), Pch 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h64 : s5.core.ptrs 64 = s.core.ptrs 64 := by
    rw [P5 64 (by norm_num) (by norm_num), Pch 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h19 : s5.core.ptrs 19 = x := by rw [P5 19 (by norm_num) (by norm_num), d19, hx3]
  have r22 : s5.core.regs 22 = s.core.regs 22 := by
    rw [eR 22 (by norm_num) (by norm_num) (by norm_num), Rch 22 (by norm_num) (by norm_num) (by norm_num)]
  have r1 : s5.core.regs 1 = 0 := by
    rw [eR 1 (by norm_num) (by norm_num) (by norm_num), Rch 1 (by norm_num) (by norm_num) (by norm_num), hr1]
  obtain ⟨u6, hu6, f1, f2, f3, fP, fR, fM, fI, fA, fB⟩ := qcmp_all Q c0 Cb K Cp X3 hE s5 e1 e2
    (by rw [P5 0 (by norm_num) (by norm_num), Pch 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h0])
    (by rw [P5 1 (by norm_num) (by norm_num), Pch 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h1]) r1
  set s6 := run Q s5 detTape u6 with hs6
  have P6 : ∀ x', x' ≠ 63 → x' ≠ 64 → s6.core.ptrs x' = s5.core.ptrs x' := fP
  obtain ⟨g1, g2, g23, g59, gP, gR, gM, gI, gW, -⟩ := qn Q c0 Cb K Cp X3 hE s6 f1 f2
    (by rw [P6 0 (by norm_num) (by norm_num), P5 0 (by norm_num) (by norm_num), Pch 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h0])
    (by rw [P6 1 (by norm_num) (by norm_num), P5 1 (by norm_num) (by norm_num), Pch 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h1])
  set s7 := run Q s6 detTape 3 with hs7
  have P7 : ∀ x', x' ≠ 23 → x' ≠ 59 → s7.core.ptrs x' = s6.core.ptrs x' := gP
  refine ⟨4 + u2 + u3 + 5 + u5 + u6 + 3, by omega, ?_⟩
  have hrun : run Q s detTape (4 + u2 + u3 + 5 + u5 + u6 + 3) = s7 := by
    rw [run_add, run_add, run_add, run_add, run_add, run_add]
  rw [hrun]
  have hD : s5.core.regs 18 = ∑ c ∈ Finset.range d, (P x c - qv c) * (P x c - qv c) := e18
  refine ⟨g1, g2, by rw [gW, f3, e3, dW, c3, b3, aW]; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g23, P6 23 (by norm_num) (by norm_num), P5 23 (by norm_num) (by norm_num),
      Pch 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h23]
  · rw [P7 37 (by norm_num) (by norm_num), P6 37 (by norm_num) (by norm_num), P5 37 (by norm_num) (by norm_num),
      q4 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num), q3a 37 (by norm_num) (by norm_num), b37]
  · rw [g59, P6 59 (by norm_num) (by norm_num), P5 59 (by norm_num) (by norm_num),
      q4 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num), q3a 59 (by norm_num) (by norm_num), e59,
      P6 58 (by norm_num) (by norm_num), P5 58 (by norm_num) (by norm_num),
      Pch 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  · intro z hz
    rw [gM, fM, eM, dM, gI, fI, eI, dI]; exact far3 z hz
  · intro x' h300' h19' h20 h23 h33 h37 h38 h48 h49 h59' h61 h62 h63' h64'
    rw [P7 x' h23 h59', P6 x' h63' h64', P5 x' h20 h38]
    exact Pch x' h300' h19' h20 h33 h37 h38 h48 h49 h61 h62
  · intro h3
    rw [P7 300 (by norm_num) (by norm_num), P6 300 (by norm_num) (by norm_num), P5 300 (by norm_num) (by norm_num),
      q4 300 (by norm_num) (by norm_num) (by norm_num) (by norm_num), hx3]
    subst h3; rw [← hx, run_ptrs_out hU 0 le_rfl]; rfl
  · intro x' h300' h8 h12 h15 h18 h22
    rw [gR, fR x' h8 h22, eR x' h12 h15 h18]; exact Rch x' h300' h12 h18
  · intro hf
    obtain ⟨k1, k2, k3⟩ := fA (by rw [h63]; exact hf)
    refine ⟨by rw [P7 63 (by norm_num) (by norm_num), k1], by rw [P7 64 (by norm_num) (by norm_num), k2, h19],
      by rw [gR, k3, hD]⟩
  · intro hf
    obtain ⟨k1, k2, k3⟩ := fB (by rw [h63]; exact hf)
    refine ⟨by rw [P7 63 (by norm_num) (by norm_num), k1, h63], fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨m1, m2⟩ := k2 (by rw [r22, hD]; exact hc)
      exact ⟨by rw [P7 64 (by norm_num) (by norm_num), m1, h64], by rw [gR, m2, r22]⟩
    · obtain ⟨m1, m2⟩ := k3 (by rw [r22, hD]; exact hc)
      exact ⟨by rw [P7 64 (by norm_num) (by norm_num), m1, h19], by rw [gR, m2, hD]⟩

end DetANN.Thm11

namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0)

include hE

omit hE in
lemma win_far (R3 : ℤ) (hR3 : 0 ≤ R3) (b0 z0 : ℤ) (hz0 : |z0| ≤ R3) (v v' : ℕ) (hne : v' ≠ v) :
    R3 < |b0 + (v : ℤ) * (2 * R3 + 1) + z0 - (b0 + (v' : ℤ) * (2 * R3 + 1))| := by
  have e : b0 + (v : ℤ) * (2 * R3 + 1) + z0 - (b0 + (v' : ℤ) * (2 * R3 + 1)) =
      ((v : ℤ) - v') * (2 * R3 + 1) + z0 := by ring
  rw [e]
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz0
  rcases lt_or_gt_of_ne hne with h | h
  · have hk : (1 : ℤ) ≤ (v : ℤ) - v' := by omega
    have : 2 * R3 + 1 ≤ ((v : ℤ) - v') * (2 * R3 + 1) := le_mul_of_one_le_left (by omega) hk
    exact lt_abs.2 (Or.inl (by linarith))
  · have hk : (v : ℤ) - v' ≤ -1 := by omega
    have : ((v : ℤ) - v') * (2 * R3 + 1) ≤ -(2 * R3 + 1) := by nlinarith
    exact lt_abs.2 (Or.inr (by linarith))

omit hE in
lemma low_far (R3 : ℤ) (hR3 : 0 ≤ R3) (b0 z : ℤ) (h : z < b0 - R3) (v : ℕ) :
    R3 < |z - (b0 + (v : ℤ) * (2 * R3 + 1))| := by
  have : (0 : ℤ) ≤ (v : ℤ) * (2 * R3 + 1) := by positivity
  exact lt_abs.2 (Or.inr (by linarith))

/-- **QV**: all windows `v < d'`, then the answer. The answer `a` is a candidate at least as close to
`q` (in squared distance `Dist`) as every candidate `x v`. -/
lemma qv_loop (Qry₃ : Program) (n3 : ℕ) (hU : UsesBelow Qry₃ n3 n3) (hlit : LitBound Qry₃ X3) (hX : 1 ≤ X3)
    (hEz : Embeds Q (zeroRegs 300 300 n3 n3) 255)
    (hEi : Embeds Q (reloc ⟨255 + 2 * n3, 300, 300, 59, 62, 223⟩ Qry₃) (255 + 2 * n3))
    (n d dp W16 L : ℕ) (hL : 0 < L) (wB wLB bT rbB b0 R3 : ℤ) (hR30 : 0 ≤ R3)
    (J : ℕ → ℕ → ℕ) (hJ : ∀ v : ℕ, v < dp → ∀ w : ℕ, w < W16 → J v w < dp) (y : ℕ → ℕ → ℝ)
    (V0 : ℕ → State) (q' : ℕ → EuclideanSpace ℝ (Fin (W16 * L)))
    (hq' : ∀ v : ℕ, v < dp → ∀ c : Fin (W16 * L), q' v c = y (J v ((c : ℕ) / L)) ((c : ℕ) % L))
    (Y : ℕ → ℤ) (tq : ℕ → ℕ) (T : ℕ) (htT : ∀ v : ℕ, v < dp → tq v ≤ T)
    (hB : ∀ v : ℕ, v < dp → PBounded (Y v) (queryState (W16 * L) (V0 v) (q' v)))
    (hXY : ∀ v : ℕ, v < dp → (X3 : ℤ) ≤ Y v) (hR : ∀ v : ℕ, v < dp → Y v * 2 ^ tq v ≤ R3)
    (hht : ∀ v : ℕ, v < dp → (run Qry₃ (queryState (W16 * L) (V0 v) (q' v)) detTape (tq v)).halted = true)
    (x : ℕ → ℕ) (hx : ∀ v : ℕ, v < dp → (run Qry₃ (queryState (W16 * L) (V0 v) (q' v)) detTape (tq v)).core.ptrs 0 = x v)
    (hxn : ∀ v : ℕ, v < dp → x v < n) (hdp : 0 < dp)
    (P : ℕ → ℕ → ℝ) (qv : ℕ → ℝ)
    (hm : ((W16 * L : ℕ) : ℤ) ≤ R3) (hsep : bT + ((dp * L : ℕ) : ℤ) < b0 - R3)
    (hlp : ∀ i : ℕ, i < n → ∀ c : ℕ, c < d → 1 + (i : ℤ) * d + c < b0 - R3)
    (hlq : 0 < b0 - R3) (hlr : ∀ i : ℕ, i < n → rbB + i < b0 - R3)
    (hlw : wB + ((dp * W16 : ℕ) : ℤ) < b0 - R3) (hlL : wLB + (dp : ℤ) < b0 - R3)
    (s : State) (hpc : s.core.pc = 202) (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0)
    (h1 : s.core.ptrs 1 = 1) (h4 : s.core.ptrs 4 = d) (h5 : s.core.ptrs 5 = dp) (h8 : s.core.ptrs 8 = W16)
    (h15 : s.core.ptrs 15 = rbB) (h23 : s.core.ptrs 23 = 0) (h37 : s.core.ptrs 37 = wB)
    (h40 : s.core.ptrs 40 = wLB) (h46 : s.core.ptrs 46 = bT) (h51 : s.core.ptrs 51 = L)
    (h58 : s.core.ptrs 58 = 2 * R3 + 1) (h59 : s.core.ptrs 59 = b0) (h63 : s.core.ptrs 63 = 1)
    (h300 : n3 = 0 → s.core.ptrs 300 = 0) (hr1 : s.core.regs 1 = 0)
    (hW : ∀ v : ℕ, v < dp → ∀ w : ℕ, w < W16 → s.integerMemory (wB + ((v * W16 + w : ℕ) : ℤ)) = J v w)
    (hLT : ∀ j : ℕ, j < dp → s.integerMemory (wLB + j) = (j : ℤ) * L)
    (hy : ∀ j : ℕ, j < dp → ∀ l : ℕ, l < L → s.core.mem (bT + ((j * L + l : ℕ) : ℤ)) = y j l)
    (hrows : ∀ i : ℕ, i < n → s.integerMemory (rbB + i) = 1 + (i : ℤ) * d)
    (hpts : ∀ i : ℕ, i < n → ∀ c : ℕ, c < d → s.core.mem (1 + (i : ℤ) * d + c) = P i c)
    (hqv : ∀ c : ℕ, c < d → s.core.mem (-1 - c) = qv c)
    (hwin : ∀ v : ℕ, v < dp → ∀ z, |z| ≤ R3 →
      s.core.mem (b0 + (v : ℤ) * (2 * R3 + 1) + z) = (V0 v).core.mem z ∧
      s.integerMemory (b0 + (v : ℤ) * (2 * R3 + 1) + z) = (V0 v).integerMemory z) :
    ∃ u, u ≤ dp * (W16 * (7 * L + 10) + 2 * n3 + 2 * T + 11 * d + 23) + 2 ∧
      (run Q s detTape u).core.pc = 252 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      ∃ a : ℕ, a < n ∧ (run Q s detTape u).core.ptrs 0 = a ∧
        ∀ v : ℕ, v < dp → ∑ c ∈ Finset.range d, (P a c - qv c) * (P a c - qv c) ≤
          ∑ c ∈ Finset.range d, (P (x v) c - qv c) * (P (x v) c - qv c) := by
  set S : ℤ := 2 * R3 + 1 with hS
  have hS0 : 0 ≤ S := by omega
  let Dist : ℕ → ℝ := fun i => ∑ c ∈ Finset.range d, (P i c - qv c) * (P i c - qv c)
  let Inv : ℕ → State → Prop := fun t st =>
    st.core.ptrs 23 = t ∧ st.core.ptrs 37 = wB + ((t * W16 : ℕ) : ℤ) ∧ st.core.ptrs 59 = b0 + (t : ℤ) * S ∧
      (∀ x', x' < 300 → x' ≠ 19 → x' ≠ 20 → x' ≠ 23 → x' ≠ 33 → x' ≠ 37 → x' ≠ 38 → x' ≠ 48 → x' ≠ 49 →
        x' ≠ 59 → x' ≠ 61 → x' ≠ 62 → x' ≠ 63 → x' ≠ 64 → st.core.ptrs x' = s.core.ptrs x') ∧
      (n3 = 0 → st.core.ptrs 300 = 0) ∧
      (∀ x', x' < 300 → x' ≠ 8 → x' ≠ 12 → x' ≠ 15 → x' ≠ 18 → x' ≠ 22 → st.core.regs x' = s.core.regs x') ∧
      (∀ z, (∀ v' : ℕ, v' < t → R3 < |z - (b0 + (v' : ℤ) * S)|) →
        st.core.mem z = s.core.mem z ∧ st.integerMemory z = s.integerMemory z) ∧
      (t = 0 → st.core.ptrs 63 = 1) ∧
      (0 < t → st.core.ptrs 63 = 0 ∧ ∃ a : ℕ, a < n ∧ st.core.ptrs 64 = a ∧ st.core.regs 22 = Dist a ∧
        ∀ v' : ℕ, v' < t → Dist a ≤ Dist (x v'))
  have hI0 : Inv 0 s := ⟨h23, by rw [h37]; simp, by rw [h59]; simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
    h300, fun _ _ _ _ _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => h63, fun h => absurd h (by omega)⟩
  set B := W16 * (7 * L + 10) + 2 * n3 + 2 * T + 11 * d + 23 with hBdef
  have hstep : ∀ t st, t < dp → Inv t st → st.core.pc = 202 → st.halted = false →
      ∃ u, u ≤ B ∧ (run Q st detTape u).core.pc = 202 ∧ (run Q st detTape u).halted = false ∧
        (run Q st detTape u).work = st.work + u ∧ Inv (t + 1) (run Q st detTape u) := by
    intro t st ht ⟨i23, i37, i59, iP, i300, iR, iM, iF0, iF1⟩ hpc' hh'
    have pp : ∀ x', x' < 300 → x' ≠ 19 → x' ≠ 20 → x' ≠ 23 → x' ≠ 33 → x' ≠ 37 → x' ≠ 38 → x' ≠ 48 → x' ≠ 49 →
        x' ≠ 59 → x' ≠ 61 → x' ≠ 62 → x' ≠ 63 → x' ≠ 64 → st.core.ptrs x' = s.core.ptrs x' := iP
    have lowM : ∀ z, z < b0 - R3 → st.core.mem z = s.core.mem z ∧ st.integerMemory z = s.integerMemory z :=
      fun z hz => iM z (fun v' _ => low_far R3 hR30 b0 z hz v')
    have htS : (0 : ℤ) ≤ (t : ℤ) * S := by positivity
    have hbv : b0 ≤ b0 + (t : ℤ) * S := by linarith
    obtain ⟨u, hu, a1, a2, a3, a23, a37, a59, aF, aP, a300, aR, aA, aB⟩ :=
      qv_body Q c0 Cb K Cp X3 hE Qry₃ n3 hU hlit hX hEz hEi n d dp W16 L t hL ht
        (wB + ((t * W16 : ℕ) : ℤ)) wLB bT rbB (b0 + (t : ℤ) * S) R3 (Y t) (J t) (hJ t ht) y
        (by have := hsep; have hm' := hm; push_cast at this hm' ⊢; linarith)
        hm (V0 t) (q' t) (hq' t ht) (tq t) (hB t ht) (hXY t ht) (hR t ht) (hht t ht) (x t) (hx t ht) (hxn t ht) P qv
        (fun i hi c hc => lt_of_lt_of_le' (low_far R3 hR30 b0 _ (hlp i hi c hc) t) le_rfl)
        (fun c hc => low_far R3 hR30 b0 _ (by have : (0 : ℤ) ≤ c := (by positivity); linarith) t)
        (fun i hi => low_far R3 hR30 b0 _ (hlr i hi) t)
        st hpc' hh'
        (by rw [pp 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h0])
        (by rw [pp 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h1])
        (by rw [pp 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h4])
        (by rw [pp 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h5])
        (by rw [pp 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h8])
        (by rw [pp 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h15])
        i23 i37
        (by rw [pp 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h40])
        (by rw [pp 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h46])
        (by rw [pp 51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h51])
        i59 i300 (by rw [iR 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hr1])
        (fun w hw => by
          have hcell : wB + ((t * W16 : ℕ) : ℤ) + (w : ℤ) = wB + ((t * W16 + w : ℕ) : ℤ) := by push_cast; ring
          have hlt : t * W16 + w < dp * W16 := by
            calc t * W16 + w < t * W16 + W16 := by omega
              _ = (t + 1) * W16 := by ring
              _ ≤ dp * W16 := Nat.mul_le_mul_right _ (by omega)
          rw [hcell, (lowM _ (by have : ((t * W16 + w : ℕ) : ℤ) < ((dp * W16 : ℕ) : ℤ) := (by exact_mod_cast hlt); linarith)).2]
          exact hW t ht w hw)
        (fun j hj => by
          rw [(lowM _ (by have : (j : ℤ) < dp := (by exact_mod_cast hj); linarith)).2]; exact hLT j hj)
        (fun j hj l hl => by
          have hlt : j * L + l < dp * L := by
            calc j * L + l < j * L + L := by omega
              _ = (j + 1) * L := by ring
              _ ≤ dp * L := Nat.mul_le_mul_right _ (by omega)
          rw [(lowM _ (by have : ((j * L + l : ℕ) : ℤ) < ((dp * L : ℕ) : ℤ) := (by exact_mod_cast hlt); linarith)).1]; exact hy j hj l hl)
        (fun i hi => by rw [(lowM _ (hlr i hi)).2]; exact hrows i hi)
        (fun i hi c hc => by rw [(lowM _ (hlp i hi c hc)).1]; exact hpts i hi c hc)
        (fun c hc => by rw [(lowM _ (by have : (0 : ℤ) ≤ c := (by positivity); linarith)).1]; exact hqv c hc)
        (fun z hz => by
          obtain ⟨m1, m2⟩ := iM (b0 + (t : ℤ) * S + z) (fun v' hv' => win_far R3 hR30 b0 z hz t v' (by omega))
          rw [m1, m2]; exact hwin t ht z hz)
    refine ⟨u, by have := htT t ht; rw [hBdef]; linarith only [hu, this], a1, a2, a3, by rw [a23]; push_cast; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [a37]; push_cast; ring
    · rw [a59, pp 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h58]; push_cast; ring
    · intro x' h300' h19 h20 h23' h33 h37' h38 h48 h49 h59' h61 h62 h63' h64
      rw [aP x' h300' h19 h20 h23' h33 h37' h38 h48 h49 h59' h61 h62 h63' h64]
      exact iP x' h300' h19 h20 h23' h33 h37' h38 h48 h49 h59' h61 h62 h63' h64
    · exact a300
    · intro x' h300' h8' h12 h15' h18 h22
      rw [aR x' h300' h8' h12 h15' h18 h22]; exact iR x' h300' h8' h12 h15' h18 h22
    · intro z hz
      obtain ⟨m1, m2⟩ := aF z (hz t (by omega))
      obtain ⟨m3, m4⟩ := iM z (fun v' hv' => hz v' (by omega))
      exact ⟨m1.trans m3, m2.trans m4⟩
    · intro h; omega
    · intro _
      rcases Nat.eq_zero_or_pos t with h0t | hpos
      · subst h0t
        obtain ⟨k1, k2, k3⟩ := aA (by rw [iF0 rfl]; norm_num)
        refine ⟨k1, x 0, hxn 0 ht, k2, k3, fun v' hv' => ?_⟩
        obtain rfl : v' = 0 := by omega
        exact le_rfl
      · obtain ⟨f63, a, ha, f64, f22, fmin⟩ := iF1 hpos
        obtain ⟨k1, k2, k3⟩ := aB (by rw [f63])
        by_cases hc : st.core.regs 22 - Dist (x t) ≤ 0
        · obtain ⟨m1, m2⟩ := k2 hc
          refine ⟨by rw [k1, f63], a, ha, by rw [m1, f64], by rw [m2, f22], fun v' hv' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hv' | rfl
          · exact fmin v' hv'
          · rw [f22] at hc; linarith
        · obtain ⟨m1, m2⟩ := k3 hc
          refine ⟨by rw [k1, f63], x t, hxn t ht, m1, m2, fun v' hv' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hv' | rfl
          · have := fmin v' hv'; rw [f22] at hc; push_neg at hc; linarith
          · exact le_rfl
  obtain ⟨u, hu, c1, c2, c3, c4⟩ := loop11 Inv dp B hstep dp 0 s (by omega) hI0 hpc hh
  obtain ⟨i23, -, -, iP, -, -, -, -, iF1⟩ := c4
  set s1 := run Q s detTape u with hs1
  have pp : ∀ x', x' < 300 → x' ≠ 19 → x' ≠ 20 → x' ≠ 23 → x' ≠ 33 → x' ≠ 37 → x' ≠ 38 → x' ≠ 48 → x' ≠ 49 →
      x' ≠ 59 → x' ≠ 61 → x' ≠ 62 → x' ≠ 63 → x' ≠ 64 → s1.core.ptrs x' = s.core.ptrs x' := iP
  obtain ⟨d1, d2, d0, -, -, -, -, dW, -⟩ := qv_exit Q c0 Cb K Cp X3 hE s1 c1 c2
    (by rw [pp 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h0])
    (by rw [pp 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h1])
    (by rw [i23, pp 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h5])
  obtain ⟨-, a, ha, f64, -, fmin⟩ := iF1 hdp
  refine ⟨u + 2, by omega, ?_⟩
  rw [run_add, ← hs1]
  exact ⟨d1, d2, by rw [dW, c3]; ring, a, ha, by rw [d0, f64], fmin⟩

end DetANN.Thm11

-- ===== T11_Math =====
namespace DetANN.Thm11

open Finset

lemma superProj_sub {d n : ℕ} (C₀ : ℝ) (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin (2 ^ k)) (z₁ z₂ : EuclideanSpace ℝ (Fin (2 ^ k))) :
    superProj C₀ k P ε v (z₁ - z₂) = superProj C₀ k P ε v z₁ - superProj C₀ k P ε v z₂ := by
  ext c
  simp [superProj, map_sub]

lemma superProj_norm {d n : ℕ} (C₀ : ℝ) (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin (2 ^ k)) (z : EuclideanSpace ℝ (Fin (2 ^ k))) :
    ‖superProj C₀ k P ε v z‖ ^ 2 = superNormSq (annBlocks C₀ k P ε) (annTuples k ε) v z := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold superNormSq
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp finFunctionFinEquiv.symm
    (fun o => ∑ r, ((annBlocks C₀ k P ε (annTuples k ε v o)) z r) ^ 2)]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro r _
  unfold superProj
  rw [WithLp.ofLp_toLp, Equiv.symm_apply_apply]

lemma padVec_injective {d : ℕ} (m : ℕ) (hd : d ≤ m) :
    Function.Injective (padVec (d := d) m) := by
  intro x y h
  ext r
  have := congrArg (fun z : EuclideanSpace ℝ (Fin m) => z ⟨r, by omega⟩) h
  simpa [padVec, r.isLt] using this

/-- The greedy blocks are balanced on the padded points. -/
lemma annBlocks_balanced :
    ∃ C₀s : ℝ, 0 < C₀s ∧ ∀ C₀ : ℝ, C₀s ≤ C₀ → ∀ (d n k : ℕ), d ≤ 2 ^ k → 2 ≤ n →
      ∀ P : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective P →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          IsBalancedBlockSystem (annTau ε) (paddedSet k P) (annBlocks C₀ k P ε) := by
  obtain ⟨C₀s, hC₀s, hG⟩ := theorem_3_2_greedy
  refine ⟨C₀s, hC₀s, fun C₀ hC₀ d n k hdk hn P hP ε hε hε1 => ?_⟩
  obtain ⟨hpm, hHH, -⟩ := sylvester_hadamard k
  have hτ : 0 < annTau ε := by unfold annTau; positivity
  have hτ1 : annTau ε < 1 := by
    unfold annTau
    have : ε ^ 2 < 1 := by nlinarith
    rw [div_lt_one (by norm_num)]; nlinarith
  have hpad := padVec_injective (d := d) (2 ^ k) hdk
  have hD0 : ∀ v ∈ diffSet k P, v ≠ 0 := by
    intro v hv
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    intro h0
    have := hP (hpad (sub_eq_zero.1 h0))
    exact absurd this (ne_of_lt hij)
  have hpair : ∀ x ∈ paddedSet k P, ∀ y ∈ paddedSet k P, x ≠ y → x - y ∈ diffSet k P ∨ y - x ∈ diffSet k P := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    have hij : i ≠ j := fun h => hxy (by rw [h])
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (Finset.mem_image.2 ⟨(i, j), by simp [h], rfl⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨(j, i), by simp [h], rfl⟩)
  have hcard : 1 ≤ (diffSet k P).card := by
    apply Finset.card_pos.2
    exact ⟨_, Finset.mem_image.2 ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp, rfl⟩⟩
  have := hG C₀ hC₀ (2 ^ k) Nat.one_le_two_pow (sylvester k) hpm (by rw [hHH]) (annTau ε) hτ hτ1
    (paddedSet k P) (diffSet k P) hD0 hpair hcard
  exact this.2.2

/-- Balanced blocks make every projected database injective. -/
lemma projDB_injective {d n k : ℕ} (hdk : d ≤ 2 ^ k) (C₀ : ℝ) (P : Fin n → EuclideanSpace ℝ (Fin d))
    (hP : Function.Injective P) (ε : ℝ) (hτ1 : annTau ε < 1)
    (hbal : IsBalancedBlockSystem (annTau ε) (paddedSet k P) (annBlocks C₀ k P ε)) (v : Fin (2 ^ k)) :
    Function.Injective (projDB C₀ k P ε v) := by
  intro i j hij
  set x := padVec (2 ^ k) (P i)
  set y := padVec (2 ^ k) (P j)
  have h0 : superNormSq (annBlocks C₀ k P ε) (annTuples k ε) v (x - y) = 0 := by
    rw [← superProj_norm, superProj_sub]
    have : superProj C₀ k P ε v x = superProj C₀ k P ε v y := hij
    rw [this, sub_self, norm_zero]; ring
  have hterm : ‖annBlocks C₀ k P ε (annTuples k ε v (fun _ => 0)) (x - y)‖ ^ 2 = 0 := by
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => by positivity)).1 h0
    exact hs (fun _ => 0) (Finset.mem_univ _)
  have hx : x ∈ paddedSet k P := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hy : y ∈ paddedSet k P := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  have hb := (hbal.2 x hx y hy (annTuples k ε v (fun _ => 0))).1
  rw [hterm] at hb
  have hc : 0 < (1 - annTau ε) / ((2 ^ k : ℕ) : ℝ) := by
    apply div_pos (by linarith); positivity
  have hn : ‖x - y‖ ^ 2 ≤ 0 := by
    by_contra hneg
    push_neg at hneg
    have : 0 < (1 - annTau ε) / ((2 ^ k : ℕ) : ℝ) * ‖x - y‖ ^ 2 := mul_pos hc hneg
    linarith
  have hxy : x = y := by
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  exact hP (padVec_injective (2 ^ k) hdk hxy)

lemma local_of_inner {d n k : ℕ} (C₀ ε : ℝ) (hε : 0 < ε) (P : Fin n → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) (x : Fin (2 ^ k) → Fin n)
    (hx : ∀ v j, ‖superProj C₀ k P ε v (padVec (2 ^ k) q) - projDB C₀ k P ε v (x v)‖ ≤
      (1 + ε / 100) * ‖superProj C₀ k P ε v (padVec (2 ^ k) q) - projDB C₀ k P ε v j‖) :
    LocalGuarantee (annBlocks C₀ k P ε) (annTuples k ε) (paddedSet k P) (padVec (2 ^ k) q)
      (fun v => padVec (2 ^ k) (P (x v))) (1 + ε / 100) := by
  intro v y hy
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
  rw [← superProj_norm, ← superProj_norm, superProj_sub, superProj_sub]
  have h := hx v j
  have hc : 0 ≤ 1 + ε / 100 := by positivity
  calc ‖superProj C₀ k P ε v (padVec (2 ^ k) q) - projDB C₀ k P ε v (x v)‖ ^ 2
      ≤ ((1 + ε / 100) * ‖superProj C₀ k P ε v (padVec (2 ^ k) q) - projDB C₀ k P ε v j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = (1 + ε / 100) ^ 2 * ‖superProj C₀ k P ε v (padVec (2 ^ k) q) - projDB C₀ k P ε v j‖ ^ 2 := by
        ring

/-- The local answer: inner `(1 + δ)`-answers on the projections plus the argmin over candidates. -/
lemma localAnswer_of {d n k : ℕ} (C₀ ε : ℝ) (hε : 0 < ε) (P : Fin n → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) (x : Fin (2 ^ k) → Fin n)
    (hx : ∀ v j, ‖superProj C₀ k P ε v (padVec (2 ^ k) q) - projDB C₀ k P ε v (x v)‖ ≤
      (1 + ε / 100) * ‖superProj C₀ k P ε v (padVec (2 ^ k) q) - projDB C₀ k P ε v j‖)
    (a : Fin n) (ha : ∀ v, ‖q - P a‖ ≤ ‖q - P (x v)‖) : LocalAnswer C₀ k P ε q a :=
  ⟨x, local_of_inner C₀ ε hε P q x hx, ha⟩

end DetANN.Thm11

-- ===== T11_PreLinks =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

lemma run_zero' (P : Program) (s : State) (ω : ℕ → Bool) : run P s ω 0 = s := rfl

lemma run_stable (P : Program) (s : State) (ω : ℕ → Bool) (t₀ : ℕ) (h : (run P s ω t₀).halted = true) :
    ∀ t', t₀ ≤ t' → run P s ω t' = run P s ω t₀ := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => rfl
  | succ t' _ ih => rw [run_succ', ih, step_halted_of P ω _ h]

/-- **The minimal halting time.** -/
lemma halt_min (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) (hs : s.halted = false)
    (ht : (run P s ω t).halted = true) :
    ∃ t₀, t₀ ≤ t ∧ 1 ≤ t₀ ∧ (run P s ω t₀).halted = true ∧ (run P s ω t₀).work = s.work + t₀ ∧
      ∀ t', t₀ ≤ t' → run P s ω t' = run P s ω t₀ := by
  classical
  have hex : ∃ t, (run P s ω t).halted = true := ⟨t, ht⟩
  set t₀ := Nat.find hex with ht₀
  have h₀ : (run P s ω t₀).halted = true := Nat.find_spec hex
  have hle : t₀ ≤ t := Nat.find_min' hex ht
  have hpos : 1 ≤ t₀ := by
    by_contra hc
    have : t₀ = 0 := by omega
    rw [this, run_zero', hs] at h₀
    exact absurd h₀ (by decide)
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, t₀ = t₁ + 1 := ⟨t₀ - 1, by omega⟩
  have hnot : (run P s ω t₁).halted = false := by
    have := Nat.find_min hex (show t₁ < t₀ by omega)
    simpa using this
  refine ⟨t₀, hle, hpos, h₀, ?_, run_stable P s ω t₀ h₀⟩
  rw [ht₁, run_succ', step_work P ω _ hnot, run_work P s ω t₁ hnot]
  ring

lemma diffSet_card_pos {d n : ℕ} (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (hn : 2 ≤ n) :
    1 ≤ (diffSet k P).card := by
  apply Finset.card_pos.2
  refine ⟨_, Finset.mem_image.2 ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, rfl⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Fin.mk_lt_mk.2 (by norm_num)

lemma momentOrder_pos (N dp : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ dp) : 0 < momentOrder N dp := by
  unfold momentOrder
  apply Nat.ceil_pos.2
  apply Real.logb_pos (by norm_num)
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (1 : ℝ) ≤ dp := by exact_mod_cast hd
  nlinarith

lemma p0_pos {d n : ℕ} (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (hn : 2 ≤ n) :
    0 < momentOrder (diffSet k P).card (2 ^ k) :=
  momentOrder_pos _ _ (diffSet_card_pos k P hn) Nat.one_le_two_pow

end DetANN.Thm11

-- ===== T11_QryData =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN

lemma run_eq_of_halted (P : Program) (s : State) (ω : ℕ → Bool) (t₁ t₂ : ℕ)
    (h₁ : (run P s ω t₁).halted = true) (h₂ : (run P s ω t₂).halted = true) : run P s ω t₁ = run P s ω t₂ := by
  rw [← run_stable P s ω t₁ h₁ (max t₁ t₂) (le_max_left _ _), run_stable P s ω t₂ h₂ (max t₁ t₂) (le_max_right _ _)]

lemma qry_inner_data {d n k : ℕ} (Pre₃ Qry₃ : Program) (X3 : ℕ) (hlitP : LitBound Pre₃ X3)
    (C : ℝ) (K Cp : ℕ) (hIS : InnerSpec Pre₃ Qry₃ C K Cp) (hn : 2 ≤ n)
    (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (C₀ : ℝ)
    (hL1 : 1 ≤ annReps C₀ k P ε) (v : Fin (2 ^ k)) (hinj : Function.Injective (projDB C₀ k P ε v))
    (tv : ℕ) (hhv : (run Pre₃ (inputState (projDB C₀ k P ε v) (ε / 100)) detTape tv).halted = true)
    (R3 : ℤ) (hroom : ∀ t' : ℕ, (t' : ℝ) ≤ innerQT Cp C₀ k P ε →
      ((n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3 : ℕ) : ℤ) * 2 ^ (tv + t') ≤ R3)
    (z : EuclideanSpace ℝ (Fin (16 ^ walkLen ε * annReps C₀ k P ε))) :
    ∃ tq : ℕ, ∃ a : Fin n, (tq : ℝ) ≤ innerQT Cp C₀ k P ε ∧
      PBounded (((n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3 : ℕ) : ℤ) * 2 ^ tv)
        (queryState _ (run Pre₃ (inputState (projDB C₀ k P ε v) (ε / 100)) detTape tv) z) ∧
      (X3 : ℤ) ≤ ((n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3 : ℕ) : ℤ) * 2 ^ tv ∧
      ((n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3 : ℕ) : ℤ) * 2 ^ tv * 2 ^ tq ≤ R3 ∧
      (run Qry₃ (queryState _ (run Pre₃ (inputState (projDB C₀ k P ε v) (ε / 100)) detTape tv) z)
        detTape tq).halted = true ∧
      (run Qry₃ (queryState _ (run Pre₃ (inputState (projDB C₀ k P ε v) (ε / 100)) detTape tv) z)
        detTape tq).core.ptrs 0 = (a : ℤ) ∧
      ∀ j : Fin n, ‖z - projDB C₀ k P ε v a‖ ≤ (1 + ε / 100) * ‖z - projDB C₀ k P ε v j‖ := by
  have hM1 : 1 ≤ 16 ^ walkLen ε * annReps C₀ k P ε := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hδ : 0 < ε / 100 := by positivity
  have hδ1 : ε / 100 < 1 / 2 := by linarith
  obtain ⟨t0, ht0, -, -, hq⟩ := hIS _ n hM1 (by omega) (projDB C₀ k P ε v) hinj (ε / 100) hδ hδ1
  have hEq := run_eq_of_halted Pre₃ (inputState (projDB C₀ k P ε v) (ε / 100)) detTape t0 tv ht0 hhv
  obtain ⟨t', ht', hw', a, ha, hg⟩ := hq z
  rw [hEq] at ht' hw' ha
  obtain ⟨tq, htq, -, hhq, hwq, hst⟩ := halt_min Qry₃ _ detTape t' rfl ht'
  rw [hst t' htq] at hw' ha
  rw [hwq] at hw'
  have hT : (tq : ℝ) ≤ innerQT Cp C₀ k P ε := by
    have e : ((0 + tq : ℕ) : ℝ) = tq := by simp
    have := hw'; rw [show (queryState _ (run Pre₃ (inputState (projDB C₀ k P ε v) (ε / 100)) detTape tv) z).work = 0
      from rfl, e] at this
    exact this
  have hnY : (n : ℤ) ≤ ((n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : n ≤ n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3)
  have hmY : ((16 ^ walkLen ε * annReps C₀ k P ε : ℕ) : ℤ) ≤ ((n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 16 ^ walkLen ε * annReps C₀ k P ε ≤ n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3)
  have hY1 : (1 : ℤ) ≤ ((n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 1 ≤ n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3)
  have hXY : (X3 : ℤ) ≤ ((n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : X3 ≤ n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3)
  have hB0 := inp_bounded (projDB C₀ k P ε v) (ε / 100) _ hnY hmY
  have hBV := bounded_run Pre₃ detTape _ _ hB0 (fun q c h => le_trans (hlitP q c h) hXY) hY1 tv
  have h2 : (1 : ℤ) ≤ 2 ^ tv := one_le_pow₀ (by norm_num)
  refine ⟨tq, a, hT, ⟨fun q => ?_, fun w => hBV.2 w⟩, ?_, ?_, hhq, ha, hg⟩
  · show |(0 : ℤ)| ≤ _; simp only [abs_zero]; positivity
  · nlinarith
  · have := hroom tq hT; rw [pow_add, ← mul_assoc] at this; exact this

end DetANN.Thm11

-- ===== T11_QrySpec =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP
  DetANN.Supplement.Thm32

lemma superProj_flat {d n : ℕ} (C₀ : ℝ) (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : Fin (2 ^ k)) (z : EuclideanSpace ℝ (Fin (2 ^ k))) (c : Fin (16 ^ walkLen ε * annReps C₀ k P ε))
    (h1 : (c : ℕ) / annReps C₀ k P ε < 16 ^ walkLen ε) (h2 : (c : ℕ) % annReps C₀ k P ε < annReps C₀ k P ε) :
    superProj C₀ k P ε v z c =
      annBlocks C₀ k P ε (annTuples k ε v (finFunctionFinEquiv.symm ⟨(c : ℕ) / annReps C₀ k P ε, h1⟩)) z
        ⟨(c : ℕ) % annReps C₀ k P ε, h2⟩ := by
  have e : finProdFinEquiv.symm c = (⟨(c : ℕ) / annReps C₀ k P ε, h1⟩, ⟨(c : ℕ) % annReps C₀ k P ε, h2⟩) := by
    rw [finProdFinEquiv_symm_apply]; ext <;> simp [Fin.coe_divNat, Fin.coe_modNat]
  simp only [superProj, e]

lemma dist_sum_eq {d n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ∑ c ∈ Finset.range d,
      ((if h : (i : ℕ) < n then (if h' : c < d then P ⟨i, h⟩ ⟨c, h'⟩ else 0) else 0) -
        (if h : c < d then q ⟨c, h⟩ else 0)) *
      ((if h : (i : ℕ) < n then (if h' : c < d then P ⟨i, h⟩ ⟨c, h'⟩ else 0) else 0) -
        (if h : c < d then q ⟨c, h⟩ else 0)) = ‖q - P i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [i.2, c.2, dif_pos, Fin.eta, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  ring

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0)

include hE

lemma qry_halt (s : State) (hpc : s.core.pc = 252) (hh : s.halted = false) :
    (run Q s detTape 1).halted = true ∧ (run Q s detTape 1).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 1).work = s.work + 1 := by
  have E1 := emb_trans hE (emb_oqry1 c0 Cb K Cp X3)
  have e : (oqry1 c0 Cb K Cp X3)[55]? = some .halt := rfl
  rw [show (1 : ℕ) = 0 + 1 from rfl, run_exec_at E1 hh (by rw [hpc]) e]
  simp [run, exec]

omit hE in
/-- **The outer query, one instance.** -/
lemma qry_core (Pre₃ Qry₃ : Program) (n3 : ℕ) (hU : UsesBelow Qry₃ n3 n3) (hlit : LitBound Qry₃ X3)
    (hlitP : LitBound Pre₃ X3) (hX : 1 ≤ X3) (C : ℝ) (hIS : InnerSpec Pre₃ Qry₃ C K Cp)
    (d n : ℕ) (hn : 2 ≤ n) (P : Fin n → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (k : ℕ) (C₀ : ℝ)
    (hL1 : 1 ≤ annReps C₀ k P ε) (hinj : ∀ v, Function.Injective (projDB C₀ k P ε v))
    (s : State) (hOS : OuterStored Pre₃ X3 (innerQT Cp C₀ k P ε) P ε C₀ k s) (q : EuclideanSpace ℝ (Fin d)) :
    ∃ t', t' ≤ 8 * d + 2 * TE (annReps C₀ k P ε) k + 38 + 2 ^ k * (16 ^ walkLen ε * (7 * annReps C₀ k P ε + 10) +
        2 * n3 + 2 * ⌊innerQT Cp C₀ k P ε⌋₊ + 11 * d + 23) ∧
      (run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape t').halted = true ∧
      (run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape t').work = t' ∧
      ∃ a : Fin n, (run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape t').core.ptrs 0 = (a : ℤ) ∧
        LocalAnswer C₀ k P ε q a := by
  have hE := emb_qryMain Qry₃ n3 c0 Cb K Cp X3
  have hEz := emb_qryZero Qry₃ n3 c0 Cb K Cp X3
  have hEi := emb_qryInner Qry₃ n3 c0 Cb K Cp X3
  obtain ⟨hdk, -, bT, RT, b0, R3, wB, wLB, rbB, f0, -, -, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14,
    hrows, hwalk, hwl, hpts, sr1, sr2, sw1, sw2, sl1, sl2, sp, sT, sRT, sR3, sTb, w1, w2, hsg, hz0,
    ⟨X, hlitX, hX1, hbI, hRX⟩, hwin⟩ := hOS
  -- the head
  obtain ⟨u1, hu1, g1, g2, g3, g0, g1', g4, g5, g8, g15, g23, g37, g40, g46, g51, g58, g59, g63, g300, gr1, gy, gF⟩ :=
    outer_qry_head _ c0 Cb K Cp X3 hE k (annReps C₀ k P ε) hL1 (annSigns C₀ k P ε) d n hn hdk s q bT RT X _ _ _ _ _ _ _ _
      sT sRT f0 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 w1 w2 hsg hz0 hlitX hX1 hbI hRX
  set s1 := run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape u1 with hs1
  -- sizes
  have hTE : (((annReps C₀ k P ε) * 2 ^ k : ℕ) : ℤ) ≤ RT := by
    have h3 : (((annReps C₀ k P ε) * 2 ^ k : ℕ) : ℤ) < ((2 ^ TE (annReps C₀ k P ε) k : ℕ) : ℤ) := by
      exact_mod_cast lt_two_pow_TE _ k
    have h2 : (2 : ℤ) ^ TE (annReps C₀ k P ε) k ≤ RT := le_trans (le_mul_of_one_le_left (by positivity) hX1) hRX
    push_cast at h3 ⊢; linarith
  have farW : ∀ z, z < bT - RT → s1.core.mem z = (queryState d s q).core.mem z ∧ s1.integerMemory z = s.integerMemory z :=
    fun z hz => gF z (lt_abs.2 (Or.inr (by linarith)))
  have farH : ∀ z, bT + RT < z → s1.core.mem z = s.core.mem z ∧ s1.integerMemory z = s.integerMemory z := fun z hz => by
    obtain ⟨m1, m2⟩ := gF z (lt_abs.2 (Or.inl (by linarith)))
    exact ⟨by rw [m1, qs_mem_far s q z (by linarith)], m2⟩
  -- the windows
  choose tv hhv hwv hroom using hwin
  choose tq aF hT hB hXY hR hht hx hg using fun v : Fin (2 ^ k) =>
    qry_inner_data Pre₃ Qry₃ X3 hlitP C K Cp hIS hn P ε hε hε1 C₀ hL1 v (hinj v) (tv v) (hhv v) R3 (hroom v)
      (superProj C₀ k P ε v (padVec (2 ^ k) q))
  have hQT0 : (0 : ℝ) ≤ innerQT Cp C₀ k P ε := by unfold innerQT; positivity
  set Y0 : ℤ := ((n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3 : ℕ) : ℤ) with hY0
  have hm : ((16 ^ walkLen ε * annReps C₀ k P ε : ℕ) : ℤ) ≤ R3 := by
    have h := hroom ⟨0, Nat.two_pow_pos k⟩ 0 (by simpa using hQT0)
    have h1 : (1 : ℤ) ≤ 2 ^ (tv ⟨0, Nat.two_pow_pos k⟩ + 0) := one_le_pow₀ (by norm_num)
    have h2 : ((16 ^ walkLen ε * annReps C₀ k P ε : ℕ) : ℤ) ≤ Y0 := by
      rw [hY0]; exact_mod_cast (by omega : 16 ^ walkLen ε * annReps C₀ k P ε ≤ n + 16 ^ walkLen ε * annReps C₀ k P ε + 1 + X3)
    have h0 : (0 : ℤ) ≤ Y0 := by positivity
    exact le_trans h2 (le_trans (le_mul_of_one_le_right h0 h1) h)
  let J : ℕ → ℕ → ℕ := fun v w => if h : v < 2 ^ k ∧ w < 16 ^ walkLen ε then
    ((annTuples k ε ⟨v, h.1⟩ (finFunctionFinEquiv.symm ⟨w, h.2⟩) : Fin (2 ^ k)) : ℕ) else 0
  let y : ℕ → ℕ → ℝ := fun j l => if h : j < 2 ^ k ∧ l < annReps C₀ k P ε then
    annBlocks C₀ k P ε ⟨j, h.1⟩ (padVec (2 ^ k) q) ⟨l, h.2⟩ else 0
  let V0 : ℕ → State := fun v => if h : v < 2 ^ k then
    run Pre₃ (inputState (projDB C₀ k P ε ⟨v, h⟩) (ε / 100)) detTape (tv ⟨v, h⟩) else s
  let q' : ℕ → EuclideanSpace ℝ (Fin (16 ^ walkLen ε * annReps C₀ k P ε)) := fun v =>
    if h : v < 2 ^ k then superProj C₀ k P ε ⟨v, h⟩ (padVec (2 ^ k) q) else 0
  let Yf : ℕ → ℤ := fun v => if h : v < 2 ^ k then Y0 * 2 ^ (tv ⟨v, h⟩) else 0
  let tqf : ℕ → ℕ := fun v => if h : v < 2 ^ k then tq ⟨v, h⟩ else 0
  let xf : ℕ → ℕ := fun v => if h : v < 2 ^ k then (aF ⟨v, h⟩ : ℕ) else 0
  let P' : ℕ → ℕ → ℝ := fun i c => if h : i < n then (if h' : c < d then P ⟨i, h⟩ ⟨c, h'⟩ else 0) else 0
  let qv : ℕ → ℝ := fun c => if h : c < d then q ⟨c, h⟩ else 0
  have hb0 : bT + RT < b0 - R3 := sTb
  obtain ⟨u2, hu2, e1, e2, e3, a, ha, e0, hmin⟩ := qv_loop _ c0 Cb K Cp X3 hE Qry₃ n3 hU hlit hX hEz hEi
    n d (2 ^ k) (16 ^ walkLen ε) (annReps C₀ k P ε) hL1 wB wLB bT rbB b0 R3 sR3 J
    (fun v hv w hw => by simp only [J, dif_pos (And.intro hv hw)]; exact Fin.isLt _) y V0 q'
    (fun v hv c => by
      have h1 : (c : ℕ) / annReps C₀ k P ε < 16 ^ walkLen ε := (Nat.div_lt_iff_lt_mul hL1).2 c.2
      have h2 : (c : ℕ) % annReps C₀ k P ε < annReps C₀ k P ε := Nat.mod_lt _ hL1
      simp only [q', dif_pos hv, superProj_flat C₀ k P ε _ _ c h1 h2, J, dif_pos (And.intro hv h1), y,
        dif_pos (And.intro (Fin.isLt _) h2), Fin.eta])
    Yf tqf ⌊innerQT Cp C₀ k P ε⌋₊
    (fun v hv => by simp only [tqf, dif_pos hv]; exact Nat.le_floor (hT ⟨v, hv⟩))
    (fun v hv => by simp only [Yf, V0, q', dif_pos hv]; exact hB ⟨v, hv⟩)
    (fun v hv => by simp only [Yf, dif_pos hv]; exact hXY ⟨v, hv⟩)
    (fun v hv => by simp only [Yf, tqf, dif_pos hv]; exact hR ⟨v, hv⟩)
    (fun v hv => by simp only [V0, q', tqf, dif_pos hv]; exact hht ⟨v, hv⟩)
    xf (fun v hv => by simp only [V0, q', tqf, xf, dif_pos hv]; exact hx ⟨v, hv⟩)
    (fun v hv => by simp only [xf, dif_pos hv]; exact (aF ⟨v, hv⟩).2) (Nat.two_pow_pos k) P' qv hm
    (by have := hTE; push_cast at this ⊢; rw [mul_comm]; linarith)
    (fun i hi c hc => by
      have h1 : i * d + c < n * d := by
        calc i * d + c < i * d + d := by omega
          _ = (i + 1) * d := by ring
          _ ≤ n * d := Nat.mul_le_mul_right _ (by omega)
      have h2 : ((i * d + c : ℕ) : ℤ) < ((n * d : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at h2 sp; linarith)
    (by linarith) (fun i hi => by have : (i : ℤ) < n := by exact_mod_cast hi
                                  linarith)
    (by push_cast at sw2 ⊢; rw [mul_comm]; linarith) (by push_cast at sl2 ⊢; linarith)
    s1 g1 g2 g0 g1' g4 g5 g8 g15 g23 g37 g40 g46 g51 g58 g59 g63 (fun _ => g300) gr1
    (fun v hv w hw => by
      have hlt : v * 16 ^ walkLen ε + w < 2 ^ k * 16 ^ walkLen ε := by
        calc v * 16 ^ walkLen ε + w < v * 16 ^ walkLen ε + 16 ^ walkLen ε := by omega
          _ = (v + 1) * 16 ^ walkLen ε := by ring
          _ ≤ 2 ^ k * 16 ^ walkLen ε := Nat.mul_le_mul_right _ (by omega)
      have h2 : ((v * 16 ^ walkLen ε + w : ℕ) : ℤ) < ((2 ^ k * 16 ^ walkLen ε : ℕ) : ℤ) := by exact_mod_cast hlt
      rw [(farW _ (by linarith)).2, hwalk ⟨v, hv⟩ ⟨w, hw⟩]
      simp only [J, dif_pos (And.intro hv hw)])
    (fun j hj => by
      have : (j : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hj
      rw [(farW _ (by linarith)).2, hwl ⟨j, hj⟩])
    (fun j hj l hl => by
      have := gy ⟨j, hj⟩ ⟨l, hl⟩
      simp only [y, dif_pos (And.intro hj hl)]
      rw [show bT + ((j * annReps C₀ k P ε + l : ℕ) : ℤ) = bT + ((j : ℤ) * (annReps C₀ k P ε : ℕ) + (l : ℤ)) by
        push_cast; ring, this]; rfl)
    (fun i hi => by
      have : (i : ℤ) < n := by exact_mod_cast hi
      rw [(farW _ (by linarith)).2, hrows ⟨i, hi⟩])
    (fun i hi c hc => by
      have h1 : i * d + c < n * d := by
        calc i * d + c < i * d + d := by omega
          _ = (i + 1) * d := by ring
          _ ≤ n * d := Nat.mul_le_mul_right _ (by omega)
      have h2 : ((i * d + c : ℕ) : ℤ) < ((n * d : ℕ) : ℤ) := by exact_mod_cast h1
      have e : (1 : ℤ) + (i : ℤ) * d + c = 1 + ((i * d + c : ℕ) : ℤ) := by push_cast; ring
      rw [e, (farW _ (by push_cast at h2 sp ⊢; linarith)).1, qs_mem_far s q _ (by positivity), hpts ⟨i, hi⟩ ⟨c, hc⟩]
      simp only [P', dif_pos hi, dif_pos hc])
    (fun c hc => by
      rw [(farW _ (by have : (0 : ℤ) ≤ c := by positivity
                      linarith)).1, qs_mem_q s q c hc]
      simp only [qv, dif_pos hc])
    (fun v hv z hz => by
      have hS : (0 : ℤ) ≤ (v : ℤ) * (2 * R3 + 1) := by positivity
      obtain ⟨m1, m2⟩ := farH (b0 + (v : ℤ) * (2 * R3 + 1) + z) (by have := (abs_le.1 hz).1; linarith)
      obtain ⟨w1', w2'⟩ := hwv ⟨v, hv⟩ z hz
      simp only [V0, dif_pos hv]
      exact ⟨m1.trans w1', m2.trans w2'⟩)
  set s2 := run (outerQry Qry₃ n3 c0 Cb K Cp X3) s1 detTape u2 with hs2
  obtain ⟨k1, k2, k3⟩ := qry_halt _ c0 Cb K Cp X3 hE s2 e1 e2
  refine ⟨u1 + u2 + 1, by omega, ?_⟩
  rw [run_add, run_add, ← hs1, ← hs2]
  refine ⟨k1, by rw [k3, e3, g3], ⟨a, ha⟩, by rw [k2, e0], ?_⟩
  refine localAnswer_of C₀ ε hε P q aF (fun v j => hg v j) ⟨a, ha⟩ (fun v => ?_)
  have h := hmin v v.2
  simp only [xf, dif_pos v.2, Fin.eta] at h
  have e1' := dist_sum_eq P q ⟨a, ha⟩
  have e2' := dist_sum_eq P q (aF v)
  rw [e1', e2'] at h
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

end DetANN.Thm11

namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN

theorem outer_qry_spec_bounded_lit_pf :
    ∀ (Pre₃ Qry₃ : Program), DetProgram Pre₃ → DetProgram Qry₃ →
      ∀ (n3 X3 : ℕ), UsesBelow Qry₃ n3 n3 → LitBound Qry₃ X3 → LitBound Pre₃ X3 → 1 ≤ X3 →
        ∀ (C : ℝ) (K Cp Cb : ℕ), 1 < C → C ≤ Cb → InnerSpec Pre₃ Qry₃ C K Cp →
          ∃ c0min : ℕ, ∀ c0 : ℕ, c0min ≤ c0 → ∃ Cq Kq : ℕ, ∀ d n : ℕ, 1 ≤ d → d ≤ n → 2 ≤ n →
            ∀ P : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective P →
              ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (k : ℕ) (C₀ : ℝ) (s : State), (c0 : ℝ) ≤ C₀ → C₀ ≤ 2 * c0 + 1 →
                OuterStored Pre₃ X3 (innerQT Cp C₀ k P ε) P ε C₀ k s →
                ∀ q : EuclideanSpace ℝ (Fin d), ∃ t' : ℕ,
                  (run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape t').halted = true ∧
                  ((run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape t').work : ℝ) ≤
                    (Cq : ℝ) * ((d : ℝ) ^ 2 + d * ε⁻¹ ^ Kq * (1 + Real.log n) ^ Kq) ∧
                  ∃ a : Fin n,
                    (run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape t').core.ptrs 0 =
                      (a : ℤ) ∧ LocalAnswer C₀ k P ε q a := by
  intro Pre₃ Qry₃ _ _ n3 X3 hU hlit hlitP hX C K Cp Cb _ _ hIS
  obtain ⟨C₀s, hC₀s, hbal⟩ := annBlocks_balanced
  refine ⟨⌈C₀s⌉₊, fun c0 hc0 => ?_⟩
  obtain ⟨Cq, Kq, hT⟩ := outer_qry_time c0 n3 Cp
  refine ⟨Cq, Kq, fun d n hd hdn hn P hP ε hε hε1 k C₀ s hc0C hC0u hOS q => ?_⟩
  have hC0s : C₀s ≤ C₀ :=
    (Nat.le_ceil C₀s).trans ((by exact_mod_cast hc0 : (⌈C₀s⌉₊ : ℝ) ≤ c0).trans hc0C)
  have hdk : d ≤ 2 ^ k := hOS.1
  have hk2 : 2 ^ k < 2 * d := hOS.2.1
  have hbl := hbal C₀ hC0s d n k hdk hn P hP ε hε hε1
  have hτ1 : annTau ε < 1 := by
    unfold annTau
    have h2 : ε ^ 2 < 1 := by rw [sq]; exact mul_lt_one_of_nonneg_of_lt_one_left hε.le hε1 hε1.le
    rw [div_lt_one (by norm_num)]; linarith only [h2]
  have hinj := projDB_injective hdk C₀ P hP ε hτ1 hbl
  have hL1 : 1 ≤ annReps C₀ k P ε := by
    have hp := p0_pos k P hn
    have hτ : 0 < annTau ε := by unfold annTau; positivity
    have hC : 0 < C₀ := lt_of_lt_of_le hC₀s hC0s
    have hp' : (0 : ℝ) < (momentOrder (diffSet k P).card (2 ^ k) : ℝ) := by exact_mod_cast hp
    exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity)))
  obtain ⟨t', ht', hh, hw, a, ha, hA⟩ :=
    qry_core c0 Cb K Cp X3 Pre₃ Qry₃ n3 hU hlit hlitP hX C hIS d n hn P ε hε hε1 k C₀ hL1 hinj s hOS q
  refine ⟨t', hh, ?_, a, ha, hA⟩
  rw [hw]
  exact (Nat.cast_le.2 ht').trans
    (hT d n k hd hdn hn hk2 P ε hε hε1 C₀ (le_trans (by positivity) hc0C) hC0u)

end DetANN.Thm11

namespace DetANN

namespace Thm11

open PNormReg PNormRegLib

theorem _root_.solution :
    ∀ (Pre₃ Qry₃ : Program), DetProgram Pre₃ → DetProgram Qry₃ →
      ∀ (n3 X3 : ℕ), UsesBelow Qry₃ n3 n3 → LitBound Qry₃ X3 → LitBound Pre₃ X3 → 1 ≤ X3 →
        ∀ (C : ℝ) (K Cp Cb : ℕ), 1 < C → C ≤ Cb → InnerSpec Pre₃ Qry₃ C K Cp →
          ∃ c0min : ℕ, ∀ c0 : ℕ, c0min ≤ c0 → ∃ Cq Kq : ℕ, ∀ d n : ℕ, 1 ≤ d → d ≤ n → 2 ≤ n →
            ∀ P : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective P →
              ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (k : ℕ) (C₀ : ℝ) (s : State), (c0 : ℝ) ≤ C₀ → C₀ ≤ 2 * c0 + 1 →
                OuterStored Pre₃ X3 (innerQT Cp C₀ k P ε) P ε C₀ k s →
                ∀ q : EuclideanSpace ℝ (Fin d), ∃ t' : ℕ,
                  (run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape t').halted = true ∧
                  ((run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape t').work : ℝ) ≤
                    (Cq : ℝ) * ((d : ℝ) ^ 2 + d * ε⁻¹ ^ Kq * (1 + Real.log n) ^ Kq) ∧
                  ∃ a : Fin n,
                    (run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape t').core.ptrs 0 =
                      (a : ℤ) ∧ LocalAnswer C₀ k P ε q a :=
  DetANN.Thm11.outer_qry_spec_bounded_lit_pf

end Thm11

end DetANN
