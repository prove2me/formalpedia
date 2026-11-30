-- Prove2me | solution 1 for DetANN.Thm11.outer_pre_phase_c
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T10:39:54.6624+00:00
-- url     : https://prove2.me/submissions/c75b1eb4-3569-4261-acb7-7fb15a64dcc4

import Mathlib
import Definitions.hex_e8.hex_39.Def_DetANN_Thm11_PreAux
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
import Definitions.hex_b1.hex_94.Def_DetANN_Supplement_Greedy
import Theorems.hex_21.hex_58.Thm_PNormRegLib_step_eq_exec
import Theorems.hex_6c.hex_bb.Thm_PNormRegLib_bounded_run
import Theorems.hex_d8.hex_a0.Thm_PNormRegLib_sim_exec
import Theorems.hex_e9.hex_b1.Thm_PNormRegLib_sim_halt
import Theorems.hex_6c.hex_0e.Thm_DetANN_Supplement_Thm32_ev_signed_frame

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

lemma len_pre (q : ℚ) : (pre q 0).length = 407 := by
  have a : (preA q 0).length = 41 := rfl
  have b0 : (preB0 q 0).length = 51 := rfl
  have b1 : (preB1 q 0).length = 73 := rfl
  have b2 : (preB2 q 0).length = 53 := rfl
  have b3 : (preB3 q 0).length = 41 := rfl
  have b4 : (preB4 q 0).length = 48 := rfl
  have b5 : (preB5 q 0).length = 67 := rfl
  have b6 : (preB6 q 0).length = 10 := rfl
  simp only [pre, List.length_append, a, b0, b1, b2, b3, b4, b5, b6, len_fw]

lemma len_reloc_pre {p : RelocParams} {q : ℚ} : (reloc p (pre q 0)).length = 814 := by
  rw [len_reloc, len_pre]

lemma len_reloc_ev {p : RelocParams} : (reloc p (ev 0)).length = 160 := by
  rw [len_reloc, ev_len]

lemma len_opre0 (c0 Cb K Cp X3 : ℕ) : (opre0 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre1 (c0 Cb K Cp X3 : ℕ) : (opre1 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre2 (c0 Cb K Cp X3 : ℕ) : (opre2 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre3 (c0 Cb K Cp X3 : ℕ) : (opre3 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre4 (c0 Cb K Cp X3 : ℕ) : (opre4 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre5 (c0 Cb K Cp X3 : ℕ) : (opre5 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre6 (c0 Cb K Cp X3 : ℕ) : (opre6 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre7 (c0 Cb K Cp X3 : ℕ) : (opre7 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre8 (c0 Cb K Cp X3 : ℕ) : (opre8 c0 Cb K Cp X3).length = 5 := rfl

lemma len_opre9 (c0 Cb K Cp X3 : ℕ) : (opre9 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre10 (c0 Cb K Cp X3 : ℕ) : (opre10 c0 Cb K Cp X3).length = 31 := rfl

lemma emb_opre10 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre10 c0 Cb K Cp X3) 1359 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (h))))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre2, len_opre3, len_opre4, len_opre5, len_opre6, len_opre7, len_opre8, len_opre9, len_reloc_pre, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_ev_pre (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0)) 1390 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (h)))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre10, len_opre2, len_opre3, len_opre4, len_opre5, len_opre6, len_opre7, len_opre8, len_opre9, len_reloc_pre, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_opre11 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre11 c0 Cb K Cp X3) 1550 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (h))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre10, len_opre2, len_opre3, len_opre4, len_opre5, len_opre6, len_opre7, len_opre8, len_opre9, len_reloc_ev, len_reloc_pre, Nat.zero_add, Nat.reduceAdd] using h2

end DetANN.Thm11

-- ===== T11_PreSegC =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

/-- Point `i`: its row in the input. -/
lemma pi_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (rv : ℤ) (s : State)
    (hpc : s.core.pc = 1373) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 15 + s.core.ptrs 9) = rv)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 3) :
    (run Q s detTape 4).core.pc = 1377 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 20 = s.core.ptrs 15 + s.core.ptrs 9 ∧
      (run Q s detTape 4).core.ptrs 38 = 0 ∧
      (run Q s detTape 4).core.ptrs 48 = rv ∧
      (∀ x, x ≠ 20 → x ≠ 38 → x ≠ 48 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS1359 := emb_trans hE (emb_opre10 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 hb0 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 15 + ptrs 9 → im z = rv := fun z hz => hz ▸ fi0
  rw [hpc]
  rw [run_exec_at (i := 14) hS1359 rfl rfl rfl, cw_exec_at (i := 14) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 15) hS1359 rfl rfl rfl, cw_exec_at (i := 15) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 16) hS1359 rfl rfl rfl, cw_exec_at (i := 16) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0]
  rw [run_exec_at (i := 17) hS1359 rfl rfl rfl, cw_exec_at (i := 17) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma pi_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1373) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 3 ≤ s.core.ptrs 9) :
    (run Q s detTape 1).core.pc = 1578 ∧
      (run Q s detTape 1).halted = false ∧
      (run Q s detTape 1).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 1).core.regs = s.core.regs ∧
      (run Q s detTape 1).core.mem = s.core.mem ∧
      (run Q s detTape 1).integerMemory = s.integerMemory ∧
      (run Q s detTape 1).work = s.work + 1 ∧
      cellsWritten Q s 1 = ∅ := by
  have hS1359 := emb_trans hE (emb_opre10 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 14) hS1359 rfl rfl rfl, cw_exec_at (i := 14) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by simp)⟩

/-- Query cell `-1-c` of `W_T` := coordinate `c < d` of the point. -/
lemma qc_pt (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (xv : ℝ) (s : State)
    (hpc : s.core.pc = 1377) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fr0 : s.core.mem (s.core.ptrs 48 + s.core.ptrs 38) = xv)
    (hb0 : s.core.ptrs 38 < s.core.ptrs 5)
    (hb1 : s.core.ptrs 38 < s.core.ptrs 4) :
    (run Q s detTape 11).core.pc = 1377 ∧
      (run Q s detTape 11).halted = false ∧
      (run Q s detTape 11).core.ptrs 20 = -s.core.ptrs 38 + s.core.ptrs 46 - 1 ∧
      (run Q s detTape 11).core.ptrs 38 = s.core.ptrs 38 + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 38 → (run Q s detTape 11).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 11).core.regs 12 = xv ∧
      (∀ x, x ≠ 12 → (run Q s detTape 11).core.regs x = s.core.regs x) ∧
      (run Q s detTape 11).core.mem (-s.core.ptrs 38 + s.core.ptrs 46 - 1) = xv ∧
      (∀ z, z ≠ -s.core.ptrs 38 + s.core.ptrs 46 - 1 → (run Q s detTape 11).core.mem z = s.core.mem z) ∧
      (run Q s detTape 11).integerMemory = s.integerMemory ∧
      (run Q s detTape 11).work = s.work + 11 ∧
      ∀ c ∈ cellsWritten Q s 11, c = (true, -s.core.ptrs 38 + s.core.ptrs 46 - 1) := by
  have hS1359 := emb_trans hE (emb_opre10 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fr0 hb0 hb1 ⊢
  subst hh
  have er0 : ∀ z, z = ptrs 48 + ptrs 38 → mem z = xv := fun z hz => hz ▸ fr0
  rw [hpc]
  rw [run_exec_at (i := 18) hS1359 rfl rfl rfl, cw_exec_at (i := 18) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 19) hS1359 rfl rfl rfl, cw_exec_at (i := 19) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS1359 rfl rfl rfl, cw_exec_at (i := 20) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 21) hS1359 rfl rfl rfl, cw_exec_at (i := 21) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [er0]
  rw [run_exec_at (i := 22) hS1359 rfl rfl rfl, cw_exec_at (i := 22) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 24) hS1359 rfl rfl rfl, cw_exec_at (i := 24) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 25) hS1359 rfl rfl rfl, cw_exec_at (i := 25) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 26) hS1359 rfl rfl rfl, cw_exec_at (i := 26) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 27) hS1359 rfl rfl rfl, cw_exec_at (i := 27) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 28) hS1359 rfl rfl rfl, cw_exec_at (i := 28) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 29) hS1359 rfl rfl rfl, cw_exec_at (i := 29) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

/-- Query cell `-1-c` of `W_T` := 0 for `d ≤ c < d'`. -/
lemma qc_zero (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1377) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 38 < s.core.ptrs 5)
    (hb1 : s.core.ptrs 4 ≤ s.core.ptrs 38) :
    (run Q s detTape 9).core.pc = 1377 ∧
      (run Q s detTape 9).halted = false ∧
      (run Q s detTape 9).core.ptrs 20 = -s.core.ptrs 38 + s.core.ptrs 46 - 1 ∧
      (run Q s detTape 9).core.ptrs 38 = s.core.ptrs 38 + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 38 → (run Q s detTape 9).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 9).core.regs 12 = (0 : ℝ) ∧
      (∀ x, x ≠ 12 → (run Q s detTape 9).core.regs x = s.core.regs x) ∧
      (run Q s detTape 9).core.mem (-s.core.ptrs 38 + s.core.ptrs 46 - 1) = (0 : ℝ) ∧
      (∀ z, z ≠ -s.core.ptrs 38 + s.core.ptrs 46 - 1 → (run Q s detTape 9).core.mem z = s.core.mem z) ∧
      (run Q s detTape 9).integerMemory = s.integerMemory ∧
      (run Q s detTape 9).work = s.work + 9 ∧
      ∀ c ∈ cellsWritten Q s 9, c = (true, -s.core.ptrs 38 + s.core.ptrs 46 - 1) := by
  have hS1359 := emb_trans hE (emb_opre10 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 hb1 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 18) hS1359 rfl rfl rfl, cw_exec_at (i := 18) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 19) hS1359 rfl rfl rfl, cw_exec_at (i := 19) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 23) hS1359 rfl rfl rfl, cw_exec_at (i := 23) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 24) hS1359 rfl rfl rfl, cw_exec_at (i := 24) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 25) hS1359 rfl rfl rfl, cw_exec_at (i := 25) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 26) hS1359 rfl rfl rfl, cw_exec_at (i := 26) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 27) hS1359 rfl rfl rfl, cw_exec_at (i := 27) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 28) hS1359 rfl rfl rfl, cw_exec_at (i := 28) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 29) hS1359 rfl rfl rfl, cw_exec_at (i := 29) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

/-- Zero `ev`'s pointer 0; enter the relocated `ev`. -/
lemma qc_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1377) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 5 ≤ s.core.ptrs 38) :
    (run Q s detTape 2).core.pc = 1390 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs 200 = 0 ∧
      (∀ x, x ≠ 200 → (run Q s detTape 2).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ := by
  have hS1359 := emb_trans hE (emb_opre10 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 18) hS1359 rfl rfl rfl, cw_exec_at (i := 18) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 30) hS1359 rfl rfl rfl, cw_exec_at (i := 30) hS1359 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma sv_init (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1550) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2) :
    (run Q s detTape 3).core.pc = 1553 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 23 = 0 ∧
      (run Q s detTape 3).core.ptrs 37 = s.core.ptrs 36 ∧
      (run Q s detTape 3).core.ptrs 59 = s.core.ptrs 57 ∧
      (∀ x, x ≠ 23 → x ≠ 37 → x ≠ 59 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS1550 := emb_trans hE (emb_opre11 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 0) hS1550 rfl rfl rfl, cw_exec_at (i := 0) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 1) hS1550 rfl rfl rfl, cw_exec_at (i := 1) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 2) hS1550 rfl rfl rfl, cw_exec_at (i := 2) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma sv_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1553) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 23 < s.core.ptrs 5) :
    (run Q s detTape 3).core.pc = 1556 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 38 = 0 ∧
      (run Q s detTape 3).core.ptrs 49 = s.core.ptrs 59 + s.core.ptrs 60 ∧
      (∀ x, x ≠ 38 → x ≠ 49 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ := by
  have hS1550 := emb_trans hE (emb_opre11 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 3) hS1550 rfl rfl rfl, cw_exec_at (i := 3) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 4) hS1550 rfl rfl rfl, cw_exec_at (i := 4) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 5) hS1550 rfl rfl rfl, cw_exec_at (i := 5) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Next point. -/
lemma sv_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1553) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 5 ≤ s.core.ptrs 23) :
    (run Q s detTape 4).core.pc = 1373 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 4).core.ptrs 60 = s.core.ptrs 60 + s.core.ptrs 52 ∧
      (∀ x, x ≠ 9 → x ≠ 60 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS1550 := emb_trans hE (emb_opre11 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 3) hS1550 rfl rfl rfl, cw_exec_at (i := 3) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 25) hS1550 rfl rfl rfl, cw_exec_at (i := 25) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 26) hS1550 rfl rfl rfl, cw_exec_at (i := 26) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 27) hS1550 rfl rfl rfl, cw_exec_at (i := 27) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Walk `w` of vertex `v` ends at `j`; its block starts at `b_T + j L`. -/
lemma sw_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (jv av : ℤ) (s : State)
    (hpc : s.core.pc = 1556) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 37) = jv)
    (fi1 : s.integerMemory (s.core.ptrs 40 + jv) = av)
    (hb0 : s.core.ptrs 38 < s.core.ptrs 8) :
    (run Q s detTape 6).core.pc = 1562 ∧
      (run Q s detTape 6).halted = false ∧
      (run Q s detTape 6).core.ptrs 20 = s.core.ptrs 40 + jv ∧
      (run Q s detTape 6).core.ptrs 33 = jv ∧
      (run Q s detTape 6).core.ptrs 48 = av + s.core.ptrs 46 ∧
      (run Q s detTape 6).core.ptrs 61 = 0 ∧
      (∀ x, x ≠ 20 → x ≠ 33 → x ≠ 48 → x ≠ 61 → (run Q s detTape 6).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 6).core.regs = s.core.regs ∧
      (run Q s detTape 6).core.mem = s.core.mem ∧
      (run Q s detTape 6).integerMemory = s.integerMemory ∧
      (run Q s detTape 6).work = s.work + 6 ∧
      cellsWritten Q s 6 = ∅ := by
  have hS1550 := emb_trans hE (emb_opre11 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 fi1 hb0 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 37 → im z = jv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = ptrs 40 + jv → im z = av := fun z hz => hz ▸ fi1
  rw [hpc]
  rw [run_exec_at (i := 6) hS1550 rfl rfl rfl, cw_exec_at (i := 6) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 7) hS1550 rfl rfl rfl, cw_exec_at (i := 7) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 8) hS1550 rfl rfl rfl, cw_exec_at (i := 8) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 9) hS1550 rfl rfl rfl, cw_exec_at (i := 9) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 10) hS1550 rfl rfl rfl, cw_exec_at (i := 10) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 11) hS1550 rfl rfl rfl, cw_exec_at (i := 11) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

lemma sw_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1556) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 8 ≤ s.core.ptrs 38) :
    (run Q s detTape 4).core.pc = 1553 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 23 = s.core.ptrs 23 + 1 ∧
      (run Q s detTape 4).core.ptrs 59 = s.core.ptrs 59 + s.core.ptrs 58 ∧
      (∀ x, x ≠ 23 → x ≠ 59 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS1550 := emb_trans hE (emb_opre11 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 6) hS1550 rfl rfl rfl, cw_exec_at (i := 6) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 22) hS1550 rfl rfl rfl, cw_exec_at (i := 22) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 23) hS1550 rfl rfl rfl, cw_exec_at (i := 23) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 24) hS1550 rfl rfl rfl, cw_exec_at (i := 24) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Copy one coordinate of `A_j(pad P_i)` into `W_v`. -/
lemma sl_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (xv : ℝ) (s : State)
    (hpc : s.core.pc = 1562) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fr0 : s.core.mem (s.core.ptrs 48 + s.core.ptrs 61) = xv)
    (hb0 : s.core.ptrs 61 < s.core.ptrs 51) :
    (run Q s detTape 7).core.pc = 1562 ∧
      (run Q s detTape 7).halted = false ∧
      (run Q s detTape 7).core.ptrs 20 = s.core.ptrs 48 + s.core.ptrs 61 ∧
      (run Q s detTape 7).core.ptrs 49 = s.core.ptrs 49 + 1 ∧
      (run Q s detTape 7).core.ptrs 61 = s.core.ptrs 61 + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 49 → x ≠ 61 → (run Q s detTape 7).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 7).core.regs 12 = xv ∧
      (∀ x, x ≠ 12 → (run Q s detTape 7).core.regs x = s.core.regs x) ∧
      (run Q s detTape 7).core.mem (s.core.ptrs 49) = xv ∧
      (∀ z, z ≠ s.core.ptrs 49 → (run Q s detTape 7).core.mem z = s.core.mem z) ∧
      (run Q s detTape 7).integerMemory = s.integerMemory ∧
      (run Q s detTape 7).work = s.work + 7 ∧
      ∀ c ∈ cellsWritten Q s 7, c = (true, s.core.ptrs 49) := by
  have hS1550 := emb_trans hE (emb_opre11 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fr0 hb0 ⊢
  subst hh
  have er0 : ∀ z, z = ptrs 48 + ptrs 61 → mem z = xv := fun z hz => hz ▸ fr0
  rw [hpc]
  rw [run_exec_at (i := 12) hS1550 rfl rfl rfl, cw_exec_at (i := 12) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 13) hS1550 rfl rfl rfl, cw_exec_at (i := 13) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 14) hS1550 rfl rfl rfl, cw_exec_at (i := 14) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [er0]
  rw [run_exec_at (i := 15) hS1550 rfl rfl rfl, cw_exec_at (i := 15) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 16) hS1550 rfl rfl rfl, cw_exec_at (i := 16) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 17) hS1550 rfl rfl rfl, cw_exec_at (i := 17) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 18) hS1550 rfl rfl rfl, cw_exec_at (i := 18) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

lemma sl_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 1562) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 51 ≤ s.core.ptrs 61) :
    (run Q s detTape 4).core.pc = 1556 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 37 = s.core.ptrs 37 + 1 ∧
      (run Q s detTape 4).core.ptrs 38 = s.core.ptrs 38 + 1 ∧
      (∀ x, x ≠ 37 → x ≠ 38 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS1550 := emb_trans hE (emb_opre11 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 12) hS1550 rfl rfl rfl, cw_exec_at (i := 12) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 19) hS1550 rfl rfl rfl, cw_exec_at (i := 19) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS1550 rfl rfl rfl, cw_exec_at (i := 20) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 21) hS1550 rfl rfl rfl, cw_exec_at (i := 21) hS1550 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

end DetANN.Thm11

-- ===== T11_Loop =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

lemma f11_refl (Wp Wr : Finset ℕ) (Wm Wi : ℤ → Prop) (s : State) : F11 Wp Wr Wm Wi s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma f11_trans {Wp Wr : Finset ℕ} {Wm Wi : ℤ → Prop} {s1 s2 s3 : State} (h1 : F11 Wp Wr Wm Wi s1 s2)
    (h2 : F11 Wp Wr Wm Wi s2 s3) : F11 Wp Wr Wm Wi s1 s3 :=
  ⟨fun y hy => (h2.1 y hy).trans (h1.1 y hy), fun y hy => (h2.2.1 y hy).trans (h1.2.1 y hy),
    fun z hz => (h2.2.2.1 z hz).trans (h1.2.2.1 z hz), fun z hz => (h2.2.2.2 z hz).trans (h1.2.2.2 z hz)⟩

lemma f11_mono {Wp Wr Wp' Wr' : Finset ℕ} {Wm Wi Wm' Wi' : ℤ → Prop} {s s' : State}
    (h : F11 Wp Wr Wm Wi s s') (hp : Wp ⊆ Wp') (hr : Wr ⊆ Wr') (hm : ∀ z, Wm z → Wm' z)
    (hi : ∀ z, Wi z → Wi' z) : F11 Wp' Wr' Wm' Wi' s s' :=
  ⟨fun y hy => h.1 y (fun e => hy (hp e)), fun y hy => h.2.1 y (fun e => hy (hr e)),
    fun z hz => h.2.2.1 z (fun e => hz (hm z e)), fun z hz => h.2.2.2 z (fun e => hz (hi z e))⟩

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

-- ===== T11_PreCL =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- QC: query cell `b_T - 1 - c := x c` for `c < d`, `:= 0` for `d ≤ c < d'`. -/
lemma qc_loop (d dp : ℕ) (src bT : ℤ) (x : ℕ → ℝ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h4 : s₀.core.ptrs 4 = d) (h5 : s₀.core.ptrs 5 = dp)
    (h46 : s₀.core.ptrs 46 = bT) (h48 : s₀.core.ptrs 48 = src) (hx : ∀ c < d, s₀.core.mem (src + c) = x c)
    (hsep : ∀ c < d, src + c < bT - dp ∨ bT ≤ src + c) :
    ∀ (m c : ℕ) (s : State), c + m = dp → s.core.ptrs 38 = (c : ℤ) →
      (∀ c' : ℕ, c' < c → s.core.mem (bT + (-1 - c')) = if c' < d then x c' else 0) →
      F11 {20, 38} {12} (fun z => bT - dp ≤ z ∧ z < bT) (fun _ => False) s₀ s → s.core.pc = 1377 →
      s.halted = false →
      ∃ u, u ≤ m * 11 ∧ (run Q s detTape u).core.pc = 1377 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 38 = (dp : ℤ) ∧
          (∀ c' : ℕ, c' < dp → (run Q s detTape u).core.mem (bT + (-1 - c')) = if c' < d then x c' else 0) ∧
          F11 {20, 38} {12} (fun z => bT - dp ≤ z ∧ z < bT) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m c s hm i38 iC iF hpc hh
  refine loop11 (Q := Q) (H := 1377) (fun (c : ℕ) (s : State) => s.core.ptrs 38 = (c : ℤ) ∧
      (∀ c' : ℕ, c' < c → s.core.mem (bT + (-1 - c')) = if c' < d then x c' else 0) ∧
      F11 {20, 38} {12} (fun z => bT - dp ≤ z ∧ z < bT) (fun _ => False) s₀ s) dp 11 ?_ m c s hm
      ⟨i38, iC, iF⟩ hpc hh
  intro c s hc ⟨i38, iC, iF⟩ hpc hh
  have q46 := (iF.1 46 (by decide)).trans h46
  have q0 := (iF.1 0 (by decide)).trans h0
  have q1 := (iF.1 1 (by decide)).trans h1
  have q2 := (iF.1 2 (by decide)).trans h2
  have hc5 : s.core.ptrs 38 < s.core.ptrs 5 := by rw [i38, (iF.1 5 (by decide)).trans h5]; exact_mod_cast hc
  have haddr : -s.core.ptrs 38 + s.core.ptrs 46 - 1 = bT + (-1 - (c : ℤ)) := by rw [i38, q46]; ring
  -- the common bookkeeping of both branches
  have fin : ∀ (u : ℕ) (xv : ℝ), u ≤ 11 → (run Q s detTape u).core.pc = 1377 → (run Q s detTape u).halted = false →
      (run Q s detTape u).core.ptrs 38 = s.core.ptrs 38 + 1 →
      (∀ y, y ≠ 20 → y ≠ 38 → (run Q s detTape u).core.ptrs y = s.core.ptrs y) →
      (∀ y, y ≠ 12 → (run Q s detTape u).core.regs y = s.core.regs y) →
      (run Q s detTape u).core.mem (-s.core.ptrs 38 + s.core.ptrs 46 - 1) = xv →
      (∀ z, z ≠ -s.core.ptrs 38 + s.core.ptrs 46 - 1 → (run Q s detTape u).core.mem z = s.core.mem z) →
      (run Q s detTape u).integerMemory = s.integerMemory → (run Q s detTape u).work = s.work + u →
      xv = (if c < d then x c else 0) →
      ∃ u, u ≤ 11 ∧ (run Q s detTape u).core.pc = 1377 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 38 = ((c + 1 : ℕ) : ℤ) ∧
          (∀ c' : ℕ, c' < c + 1 → (run Q s detTape u).core.mem (bT + (-1 - c')) = if c' < d then x c' else 0) ∧
          F11 {20, 38} {12} (fun z => bT - dp ≤ z ∧ z < bT) (fun _ => False) s₀ (run Q s detTape u)) := by
    intro u xv hu g1 g2 g4 g5 g7 g8 g9 g10 g11 hxv
    refine ⟨u, hu, g1, g2, g11, by rw [g4, i38]; push_cast; ring, fun c' hc' => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
      · rw [g9 _ (by rw [haddr]; omega), iC c' hc']
      · rw [← haddr, g8, hxv]
    · exact f11_trans iF ⟨fun y hy => g5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
        fun y hy => g7 y (by rintro rfl; simp at hy), fun z hz => g9 z (by
          rw [haddr]; rintro rfl; exact hz ⟨by omega, by omega⟩), fun z _ => by rw [g10]⟩
  rcases Nat.lt_or_ge c d with hcd | hcd
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, _⟩ := qc_pt Q c0 Cb K Cp X3 hE (x c) s hpc hh q0 q1 q2
      (by rw [(iF.1 48 (by decide)).trans h48, i38, iF.2.2.1 _ (by
          rintro ⟨h1, h2⟩; rcases hsep c hcd with h | h <;> omega)]; exact hx c hcd)
      hc5 (by rw [i38, (iF.1 4 (by decide)).trans h4]; exact_mod_cast hcd)
    exact fin 11 (x c) le_rfl g1 g2 g4 g5 g7 g8 g9 g10 g11 (by rw [if_pos hcd])
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, _⟩ := qc_zero Q c0 Cb K Cp X3 hE s hpc hh q0 q1 q2
      hc5 (by rw [i38, (iF.1 4 (by decide)).trans h4]; exact_mod_cast hcd)
    exact fin 9 0 (by norm_num) g1 g2 g4 g5 g7 g8 g9 g10 g11 (by rw [if_neg (by omega)])

/-- SL: copy the block `mem (src + l)`, `l < L`, to `dst + l`. -/
lemma sl_loop (L : ℕ) (src dst : ℤ) (x : ℕ → ℝ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h51 : s₀.core.ptrs 51 = L) (h48 : s₀.core.ptrs 48 = src)
    (hx : ∀ l < L, s₀.core.mem (src + l) = x l) (hsep : src + L ≤ dst ∨ dst + L ≤ src) :
    ∀ (m l : ℕ) (s : State), l + m = L → s.core.ptrs 61 = (l : ℤ) → s.core.ptrs 49 = dst + l →
      (∀ l' : ℕ, l' < l → s.core.mem (dst + l') = x l') →
      F11 {20, 49, 61} {12} (fun z => dst ≤ z ∧ z < dst + L) (fun _ => False) s₀ s → s.core.pc = 1562 →
      s.halted = false →
      ∃ u, u ≤ m * 7 ∧ (run Q s detTape u).core.pc = 1562 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 61 = (L : ℤ) ∧ (run Q s detTape u).core.ptrs 49 = dst + L ∧
          (∀ l' : ℕ, l' < L → (run Q s detTape u).core.mem (dst + l') = x l') ∧
          F11 {20, 49, 61} {12} (fun z => dst ≤ z ∧ z < dst + L) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m l s hm i61 i49 iC iF hpc hh
  refine loop11 (Q := Q) (H := 1562) (fun (l : ℕ) (s : State) => s.core.ptrs 61 = (l : ℤ) ∧
      s.core.ptrs 49 = dst + l ∧ (∀ l' : ℕ, l' < l → s.core.mem (dst + l') = x l') ∧
      F11 {20, 49, 61} {12} (fun z => dst ≤ z ∧ z < dst + L) (fun _ => False) s₀ s) L 7 ?_ m l s hm
      ⟨i61, i49, iC, iF⟩ hpc hh
  intro l s hl ⟨i61, i49, iC, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, _⟩ := sl_step Q c0 Cb K Cp X3 hE (x l) s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [(iF.1 48 (by decide)).trans h48, i61, iF.2.2.1 _ (by rintro ⟨h1, h2⟩; omega)]; exact hx l hl)
    (by rw [i61, (iF.1 51 (by decide)).trans h51]; exact_mod_cast hl)
  refine ⟨7, le_rfl, g1, g2, g12, by rw [g5, i61]; push_cast; ring, by rw [g4, i49]; push_cast; ring,
    fun l' hl' => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with hl' | rfl
    · rw [g10 _ (by rw [i49]; omega), iC l' hl']
    · rw [← i49, g9]
  · exact f11_trans iF ⟨fun y hy => g6 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy)
      (by rintro rfl; simp at hy), fun y hy => g8 y (by rintro rfl; simp at hy), fun z hz => g10 z (by
        rw [i49]; rintro rfl; exact hz ⟨by omega, by omega⟩), fun z _ => by rw [g11]⟩

/-- SW: for the walks `w < 16^ℓ` of one vertex, copy block `J w` of `W_T` to `dst₀ + w L`. -/
lemma sw_loop (L W16 dp : ℕ) (J : ℕ → ℕ) (hJ : ∀ w < W16, J w < dp) (bT wLB wp0 dst0 : ℤ)
    (out : ℕ → ℕ → ℝ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h8 : s₀.core.ptrs 8 = W16) (h40 : s₀.core.ptrs 40 = wLB)
    (h46 : s₀.core.ptrs 46 = bT) (h51 : s₀.core.ptrs 51 = L)
    (hW : ∀ w < W16, s₀.integerMemory (wp0 + w) = J w)
    (hLT : ∀ j < dp, s₀.integerMemory (wLB + j) = (j : ℤ) * L)
    (hout : ∀ j < dp, ∀ l < L, s₀.core.mem (bT + ((j * L + l : ℕ) : ℤ)) = out j l)
    (hsepT : bT + ((dp * L : ℕ) : ℤ) ≤ dst0) :
    ∀ (m w : ℕ) (s : State), w + m = W16 → s.core.ptrs 38 = (w : ℤ) → s.core.ptrs 37 = wp0 + w →
      s.core.ptrs 49 = dst0 + ((w * L : ℕ) : ℤ) →
      (∀ w' : ℕ, w' < w → ∀ l < L, s.core.mem (dst0 + ((w' * L + l : ℕ) : ℤ)) = out (J w') l) →
      F11 {20, 33, 37, 38, 48, 49, 61} {12} (fun z => dst0 ≤ z ∧ z < dst0 + ((W16 * L : ℕ) : ℤ))
        (fun _ => False) s₀ s → s.core.pc = 1556 → s.halted = false →
      ∃ u, u ≤ m * (10 + 7 * L) ∧ (run Q s detTape u).core.pc = 1556 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 38 = (W16 : ℤ) ∧ (run Q s detTape u).core.ptrs 37 = wp0 + W16 ∧
          (run Q s detTape u).core.ptrs 49 = dst0 + ((W16 * L : ℕ) : ℤ) ∧
          (∀ w' : ℕ, w' < W16 → ∀ l < L,
            (run Q s detTape u).core.mem (dst0 + ((w' * L + l : ℕ) : ℤ)) = out (J w') l) ∧
          F11 {20, 33, 37, 38, 48, 49, 61} {12} (fun z => dst0 ≤ z ∧ z < dst0 + ((W16 * L : ℕ) : ℤ))
            (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m w s hm i38 i37 i49 iC iF hpc hh
  refine loop11 (Q := Q) (H := 1556) (fun (w : ℕ) (s : State) => s.core.ptrs 38 = (w : ℤ) ∧
      s.core.ptrs 37 = wp0 + w ∧ s.core.ptrs 49 = dst0 + ((w * L : ℕ) : ℤ) ∧
      (∀ w' : ℕ, w' < w → ∀ l < L, s.core.mem (dst0 + ((w' * L + l : ℕ) : ℤ)) = out (J w') l) ∧
      F11 {20, 33, 37, 38, 48, 49, 61} {12} (fun z => dst0 ≤ z ∧ z < dst0 + ((W16 * L : ℕ) : ℤ))
        (fun _ => False) s₀ s) W16 (10 + 7 * L) ?_ m w s hm ⟨i38, i37, i49, iC, iF⟩ hpc hh
  intro w s hw ⟨i38, i37, i49, iC, iF⟩ hpc hh
  have hJw := hJ w hw
  have hJL : (J w + 1) * L ≤ dp * L := Nat.mul_le_mul_right _ hJw
  have hwL : (w + 1) * L ≤ W16 * L := Nat.mul_le_mul_right _ hw
  have hJLz : (J w : ℤ) * L + L ≤ ((dp * L : ℕ) : ℤ) := by
    have : J w * L + L ≤ dp * L := by rw [add_mul, one_mul] at hJL; exact hJL
    exact_mod_cast this
  have hwLz : ((w * L : ℕ) : ℤ) + L ≤ ((W16 * L : ℕ) : ℤ) := by
    have : w * L + L ≤ W16 * L := by rw [add_mul, one_mul] at hwL; exact hwL
    exact_mod_cast this
  have hL0 : (0 : ℤ) ≤ ((w * L : ℕ) : ℤ) := by positivity
  have hJ0 : (0 : ℤ) ≤ (J w : ℤ) * L := by positivity
  have q0 := (iF.1 0 (by decide)).trans h0
  have q1 := (iF.1 1 (by decide)).trans h1
  have q2 := (iF.1 2 (by decide)).trans h2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _⟩ := sw_head Q c0 Cb K Cp X3 hE (J w : ℤ)
    ((J w : ℤ) * L) s hpc hh q0 q1 q2 (by rw [i37, iF.2.2.2 _ id]; exact hW w hw)
    (by rw [(iF.1 40 (by decide)).trans h40, iF.2.2.2 _ id]; exact hLT (J w) hJw)
    (by rw [i38, (iF.1 8 (by decide)).trans h8]; exact_mod_cast hw)
  set s1 := run Q s detTape 6 with hs1
  have p1 : ∀ y, y ≠ 20 → y ≠ 33 → y ≠ 48 → y ≠ 61 → s1.core.ptrs y = s.core.ptrs y := a7
  have e48 : s1.core.ptrs 48 = (J w : ℤ) * L + bT := by rw [a5, (iF.1 46 (by decide)).trans h46]
  obtain ⟨u2, hu2, b1, b2, b3, b4, b5, bC, bF⟩ := sl_loop Q c0 Cb K Cp X3 hE L ((J w : ℤ) * L + bT)
    (dst0 + ((w * L : ℕ) : ℤ)) (out (J w)) s1
    ((p1 0 (by decide) (by decide) (by decide) (by decide)).trans q0)
    ((p1 1 (by decide) (by decide) (by decide) (by decide)).trans q1)
    ((p1 2 (by decide) (by decide) (by decide) (by decide)).trans q2)
    ((p1 51 (by decide) (by decide) (by decide) (by decide)).trans ((iF.1 51 (by decide)).trans h51)) e48
    (fun l hl => by
      have hlz : (l : ℤ) < L := by exact_mod_cast hl
      rw [a9, iF.2.2.1 _ (by rintro ⟨h1, h2⟩; linarith), ← hout (J w) hJw l hl]; congr 1; push_cast; ring)
    (Or.inl (by linarith)) L 0 s1 (by omega) (by rw [a6]; simp)
    (by rw [p1 49 (by decide) (by decide) (by decide) (by decide), i49]; simp)
    (fun l' h => absurd h (by omega)) (f11_refl _ _ _ _ _) a1 a2
  set s2 := run Q s1 detTape u2 with hs2
  have p2 : ∀ y, y ≠ 20 → y ≠ 49 → y ≠ 61 → s2.core.ptrs y = s1.core.ptrs y := fun y a b c =>
    bF.1 y (by simp [a, b, c])
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, _⟩ := sl_exit Q c0 Cb K Cp X3 hE s2 b1 b2
    ((p2 0 (by decide) (by decide) (by decide)).trans ((p1 0 (by decide) (by decide) (by decide) (by decide)).trans q0))
    ((p2 1 (by decide) (by decide) (by decide)).trans ((p1 1 (by decide) (by decide) (by decide) (by decide)).trans q1))
    ((p2 2 (by decide) (by decide) (by decide)).trans ((p1 2 (by decide) (by decide) (by decide) (by decide)).trans q2))
    (by rw [b4, p2 51 (by decide) (by decide) (by decide), p1 51 (by decide) (by decide) (by decide) (by decide),
      (iF.1 51 (by decide)).trans h51])
  refine ⟨6 + u2 + 4, by omega, ?_⟩
  rw [run_add, run_add, ← hs1, ← hs2]
  refine ⟨c1, c2, by rw [c9, b3, a11]; ring, ?_, ?_, ?_, fun w' hw' l hl => ?_, ?_⟩
  · rw [c4, p2 38 (by decide) (by decide) (by decide), p1 38 (by decide) (by decide) (by decide) (by decide), i38]
    push_cast; ring
  · rw [c3, p2 37 (by decide) (by decide) (by decide), p1 37 (by decide) (by decide) (by decide) (by decide), i37]
    push_cast; ring
  · rw [c5 49 (by decide) (by decide), b5]; push_cast; ring
  · rw [c7]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hw' with hw' | rfl
    · have h1 : w' * L + l < w * L := by
        have : (w' + 1) * L ≤ w * L := Nat.mul_le_mul_right _ hw'
        rw [add_mul, one_mul] at this; omega
      have h1z : ((w' * L + l : ℕ) : ℤ) < ((w * L : ℕ) : ℤ) := by exact_mod_cast h1
      rw [bF.2.2.1 _ (by rintro ⟨h2, h3⟩; linarith), a9]
      exact iC w' hw' l hl
    · rw [show dst0 + ((w' * L + l : ℕ) : ℤ) = dst0 + ((w' * L : ℕ) : ℤ) + (l : ℤ) by push_cast; ring]
      exact bC l hl
  · refine f11_trans iF (f11_trans ⟨fun y hy => ?_, fun y hy => by rw [a8], fun z _ => by rw [a9],
      fun z _ => by rw [a10]⟩ (f11_trans (f11_mono bF (by decide) (subset_refl _)
        (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩) (fun _ h => h))
        ⟨fun y hy => c5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy), fun y _ => by rw [c6],
          fun z _ => by rw [c7], fun z _ => by rw [c8]⟩))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact a7 y hy.1 hy.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.2

/-- SV: for every vertex `v < d'`, the walks of `v` (window `W_v` at `b₀ + v S`, point offset `ri`). -/
lemma sv_loop (L W16 dp : ℕ) (J : ℕ → ℕ → ℕ) (hJ : ∀ v < dp, ∀ w < W16, J v w < dp) (bT wLB wB b0 S ri : ℤ)
    (out : ℕ → ℕ → ℝ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h5 : s₀.core.ptrs 5 = dp) (h8 : s₀.core.ptrs 8 = W16)
    (h40 : s₀.core.ptrs 40 = wLB) (h46 : s₀.core.ptrs 46 = bT) (h51 : s₀.core.ptrs 51 = L)
    (h58 : s₀.core.ptrs 58 = S) (h60 : s₀.core.ptrs 60 = ri)
    (hW : ∀ v < dp, ∀ w < W16, s₀.integerMemory (wB + ((v * W16 + w : ℕ) : ℤ)) = J v w)
    (hLT : ∀ j < dp, s₀.integerMemory (wLB + j) = (j : ℤ) * L)
    (hout : ∀ j < dp, ∀ l < L, s₀.core.mem (bT + ((j * L + l : ℕ) : ℤ)) = out j l)
    (hri : 0 ≤ ri) (hS : ri + ((W16 * L : ℕ) : ℤ) ≤ S) (hsepT : bT + ((dp * L : ℕ) : ℤ) ≤ b0 + ri) :
    ∀ (m v : ℕ) (s : State), v + m = dp → s.core.ptrs 23 = (v : ℤ) → s.core.ptrs 59 = b0 + v * S →
      s.core.ptrs 37 = wB + ((v * W16 : ℕ) : ℤ) →
      (∀ v' : ℕ, v' < v → ∀ w < W16, ∀ l < L,
        s.core.mem (b0 + v' * S + ri + ((w * L + l : ℕ) : ℤ)) = out (J v' w) l) →
      F11 {20, 23, 33, 37, 38, 48, 49, 59, 61} {12} (SvReg b0 S ri (W16 * L) dp) (fun _ => False) s₀ s →
      s.core.pc = 1553 → s.halted = false →
      ∃ u, u ≤ m * (7 + W16 * (10 + 7 * L)) ∧ (run Q s detTape u).core.pc = 1553 ∧
        (run Q s detTape u).halted = false ∧ (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 23 = (dp : ℤ) ∧ (run Q s detTape u).core.ptrs 59 = b0 + dp * S ∧
          (run Q s detTape u).core.ptrs 37 = wB + ((dp * W16 : ℕ) : ℤ) ∧
          (∀ v' : ℕ, v' < dp → ∀ w < W16, ∀ l < L,
            (run Q s detTape u).core.mem (b0 + v' * S + ri + ((w * L + l : ℕ) : ℤ)) = out (J v' w) l) ∧
          F11 {20, 23, 33, 37, 38, 48, 49, 59, 61} {12} (SvReg b0 S ri (W16 * L) dp) (fun _ => False) s₀
            (run Q s detTape u)) := by
  intro m v s hm i23 i59 i37 iC iF hpc hh
  have hS0 : (0 : ℤ) ≤ S := by have : (0 : ℤ) ≤ ((W16 * L : ℕ) : ℤ) := by positivity
                               linarith
  refine loop11 (Q := Q) (H := 1553) (fun (v : ℕ) (s : State) => s.core.ptrs 23 = (v : ℤ) ∧
      s.core.ptrs 59 = b0 + v * S ∧ s.core.ptrs 37 = wB + ((v * W16 : ℕ) : ℤ) ∧
      (∀ v' : ℕ, v' < v → ∀ w < W16, ∀ l < L,
        s.core.mem (b0 + v' * S + ri + ((w * L + l : ℕ) : ℤ)) = out (J v' w) l) ∧
      F11 {20, 23, 33, 37, 38, 48, 49, 59, 61} {12} (SvReg b0 S ri (W16 * L) dp) (fun _ => False) s₀ s) dp
      (7 + W16 * (10 + 7 * L)) ?_ m v s hm ⟨i23, i59, i37, iC, iF⟩ hpc hh
  intro v s hv ⟨i23, i59, i37, iC, iF⟩ hpc hh
  have hvS : (0 : ℤ) ≤ (v : ℤ) * S := by positivity
  have q0 := (iF.1 0 (by decide)).trans h0
  have q1 := (iF.1 1 (by decide)).trans h1
  have q2 := (iF.1 2 (by decide)).trans h2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _⟩ := sv_head Q c0 Cb K Cp X3 hE s hpc hh q0 q1 q2
    (by rw [i23, (iF.1 5 (by decide)).trans h5]; exact_mod_cast hv)
  set s1 := run Q s detTape 3 with hs1
  have p1 : ∀ y, y ≠ 38 → y ≠ 49 → s1.core.ptrs y = s.core.ptrs y := a5
  have P1 : ∀ y, y ∉ ({20, 23, 33, 37, 38, 48, 49, 59, 61} : Finset ℕ) → s1.core.ptrs y = s₀.core.ptrs y :=
    fun y hy => by
      rw [p1 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy)]; exact iF.1 y hy
  set dst0 := b0 + v * S + ri with hdst
  obtain ⟨u2, hu2, b1, b2, b3, b4, b5, b6, bC, bF⟩ := sw_loop Q c0 Cb K Cp X3 hE L W16 dp (J v) (hJ v hv) bT wLB
    (wB + ((v * W16 : ℕ) : ℤ)) dst0 out s1 ((P1 0 (by decide)).trans h0) ((P1 1 (by decide)).trans h1)
    ((P1 2 (by decide)).trans h2) ((P1 8 (by decide)).trans h8) ((P1 40 (by decide)).trans h40)
    ((P1 46 (by decide)).trans h46) ((P1 51 (by decide)).trans h51)
    (fun w hw => by
      rw [a8, iF.2.2.2 _ id, show wB + ((v * W16 : ℕ) : ℤ) + (w : ℤ) = wB + ((v * W16 + w : ℕ) : ℤ) by
        push_cast; ring]; exact hW v hv w hw)
    (fun j hj => by rw [a8, iF.2.2.2 _ id]; exact hLT j hj)
    (fun j hj l hl => by
      have hjl : j * L + l < dp * L := by
        have : (j + 1) * L ≤ dp * L := Nat.mul_le_mul_right _ hj
        rw [add_mul, one_mul] at this; omega
      have hjlz : ((j * L + l : ℕ) : ℤ) < ((dp * L : ℕ) : ℤ) := by exact_mod_cast hjl
      rw [a7, iF.2.2.1 _ (by
        rintro ⟨v', hv', h3, h4⟩
        have : (0 : ℤ) ≤ (v' : ℤ) * S := by positivity
        linarith)]
      exact hout j hj l hl)
    (by rw [hdst]; linarith) W16 0 s1 (by omega) (by rw [a3]; simp)
    (by rw [p1 37 (by decide) (by decide), i37]; simp)
    (by rw [a4, i59, (iF.1 60 (by decide)).trans h60, hdst]; simp)
    (fun w' h => absurd h (by omega)) (f11_refl _ _ _ _ _) a1 a2
  set s2 := run Q s1 detTape u2 with hs2
  have p2 : ∀ y, y ∉ ({20, 33, 37, 38, 48, 49, 61} : Finset ℕ) → s2.core.ptrs y = s1.core.ptrs y := bF.1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, _⟩ := sw_exit Q c0 Cb K Cp X3 hE s2 b1 b2
    ((p2 0 (by decide)).trans ((P1 0 (by decide)).trans h0)) ((p2 1 (by decide)).trans ((P1 1 (by decide)).trans h1))
    ((p2 2 (by decide)).trans ((P1 2 (by decide)).trans h2))
    (by rw [b4, p2 8 (by decide), P1 8 (by decide), h8])
  refine ⟨3 + u2 + 4, by omega, ?_⟩
  rw [run_add, run_add, ← hs1, ← hs2]
  refine ⟨c1, c2, by rw [c9, b3, a9]; ring, ?_, ?_, ?_, fun v' hv' w hw l hl => ?_, ?_⟩
  · rw [c3, p2 23 (by decide), p1 23 (by decide) (by decide), i23]; push_cast; ring
  · rw [c4, p2 59 (by decide), p1 59 (by decide) (by decide), i59, p2 58 (by decide), P1 58 (by decide), h58]
    push_cast; ring
  · rw [c5 37 (by decide) (by decide), b5]; push_cast; ring
  · rw [c7]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hv' | rfl
    · have hk : (v' : ℤ) * S + S ≤ v * S := by
        have := mul_le_mul_of_nonneg_right (show ((v' : ℤ) + 1) ≤ v by exact_mod_cast hv') hS0
        linarith
      have hwl : ((w * L + l : ℕ) : ℤ) < ((W16 * L : ℕ) : ℤ) := by
        have : w * L + l < W16 * L := by
          have : (w + 1) * L ≤ W16 * L := Nat.mul_le_mul_right _ hw
          rw [add_mul, one_mul] at this; omega
        exact_mod_cast this
      have h0' : (0 : ℤ) ≤ ((w * L + l : ℕ) : ℤ) := by positivity
      rw [bF.2.2.1 _ (by rintro ⟨h3, h4⟩; linarith), a7]
      exact iC v' hv' w hw l hl
    · exact bC w hw l hl
  · refine f11_trans iF (f11_trans ⟨fun y hy => p1 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
      fun y hy => by rw [a6], fun z _ => by rw [a7], fun z _ => by rw [a8]⟩
      (f11_trans (f11_mono bF (by decide) (subset_refl _) (fun z hz => ⟨v, hv, by linarith [hz.1], by
          have := hz.2; push_cast at this ⊢; linarith⟩) (fun _ h => h))
        ⟨fun y hy => c5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy), fun y _ => by rw [c6],
          fun z _ => by rw [c7], fun z _ => by rw [c8]⟩))

end DetANN.Thm11

-- ===== T32_Assembly =====
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

section Input

variable {m N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin m)) (δ : ℝ)

end Input

lemma emb_self (Q : Program) : Embeds Q Q 0 := fun i x h => by simpa using h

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

-- ===== T11_Reloc =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN

/-- The virtual state of the window `b + [-R, R]` of `r`, at instruction `pc`. -/
noncomputable def virt (r : State) (roff qoff nQ : ℕ) (b R : ℤ) : State :=
  ⟨⟨0, fun i => r.core.regs (roff + i), fun q => if q < nQ then r.core.ptrs (qoff + q) else 0,
      fun z => r.core.mem (b + z)⟩,
    fun z => if |z| ≤ R then r.integerMemory (b + z) else 0, 0, false, 0⟩

/-- The frame of a relocated run started from `r` with base `b` and radius `R`. -/
def virtFrame (nR nQ : ℕ) (b R : ℤ) (r : State) : Frame :=
  ⟨nR, nQ, b, R, r.cursor, r.work, r.core.mem, r.integerMemory⟩

lemma virt_work (r : State) (roff qoff nQ : ℕ) (b R : ℤ) : (virt r roff qoff nQ b R).work = 0 := rfl

lemma virt_mem (r : State) (roff qoff nQ : ℕ) (b R z : ℤ) :
    (virt r roff qoff nQ b R).core.mem z = r.core.mem (b + z) := rfl

lemma virt_im (r : State) (roff qoff nQ : ℕ) (b R z : ℤ) (hz : |z| ≤ R) :
    (virt r roff qoff nQ b R).integerMemory z = r.integerMemory (b + z) := by
  simp [virt, hz]

lemma virt_ptr (r : State) (roff qoff nQ : ℕ) (b R : ℤ) (q : ℕ) (hq : q < nQ) :
    (virt r roff qoff nQ b R).core.ptrs q = r.core.ptrs (qoff + q) := by
  simp [virt, hq]

lemma virt_bounded (r : State) (roff qoff nQ : ℕ) (b R Y : ℤ) (hY : 0 ≤ Y)
    (hbP : ∀ q < nQ, |r.core.ptrs (qoff + q)| ≤ Y) (hbI : ∀ z, |z| ≤ R → |r.integerMemory (b + z)| ≤ Y) :
    PBounded Y (virt r roff qoff nQ b R) := by
  refine ⟨fun q => ?_, fun z => ?_⟩
  · simp only [virt]; split_ifs with h
    · exact hbP q h
    · simpa using hY
  · simp only [virt]; split_ifs with h
    · exact hbI z h
    · simpa using hY

/-- **A relocated run from the window of `r`.** -/
lemma reloc_virt (p : RelocParams) (P Q : Program) (nR nQ : ℕ) (X Y R : ℤ) (t : ℕ) (r : State)
    (hE : Embeds Q (reloc p P) p.cOff) (hb : p.base ≠ p.tmp)
    (hq : ∀ q < nQ, p.qoff + q ≠ p.base ∧ p.qoff + q ≠ p.tmp)
    (hU : UsesBelow P nR nQ) (hlit : LitBound P X) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hpc : r.core.pc = p.cOff) (hh : r.halted = false)
    (hbP : ∀ q < nQ, |r.core.ptrs (p.qoff + q)| ≤ Y)
    (hbI : ∀ z, |z| ≤ R → |r.integerMemory (r.core.ptrs p.base + z)| ≤ Y) (hR : Y * 2 ^ t ≤ R)
    (hht : (run P (virt r p.roff p.qoff nQ (r.core.ptrs p.base) R) detTape t).halted = true) :
    ∃ t', Agree p (virtFrame nR nQ (r.core.ptrs p.base) R r) (run Q r detTape t')
        (run P (virt r p.roff p.qoff nQ (r.core.ptrs p.base) R) detTape t) ∧
      (run Q r detTape t').core.pc = p.exit ∧ (run Q r detTape t').halted = false ∧
      cellsWritten Q r t' = (cellsWritten P (virt r p.roff p.qoff nQ (r.core.ptrs p.base) R) t).image
        (fun c => (c.1, r.core.ptrs p.base + c.2)) ∧
      (∀ x, (∀ q < nQ, x ≠ p.qoff + q) → x ≠ p.tmp → (run Q r detTape t').core.ptrs x = r.core.ptrs x) ∧
      (∀ x, (∀ i < nR, x ≠ p.roff + i) → (run Q r detTape t').core.regs x = r.core.regs x) := by
  have hY : 0 ≤ Y := by linarith
  have hS : Sim p (virtFrame nR nQ (r.core.ptrs p.base) R r) r (virt r p.roff p.qoff nQ (r.core.ptrs p.base) R) := by
    refine ⟨⟨fun i _ => rfl, fun q hq => (virt_ptr r _ _ _ _ _ q hq).symm, rfl, fun z _ => rfl,
      fun z hz => (virt_im r _ _ _ _ _ z hz).symm, fun y _ => rfl, fun y _ => rfl,
      by simp [virtFrame, virt], by simp [virtFrame, virt]⟩, hh, rfl, by rw [hpc]; rfl⟩
  exact reloc_sim_cellsF _ _ _ _ X hE ⟨hb, hq⟩ hU hlit hX t Y r _ hS
    (virt_bounded r _ _ _ _ _ Y hY hbP hbI) hXY hR hht

end DetANN.Thm11

-- ===== T11_Lit =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

lemma litBound_app {A B : Program} {X : ℤ} (hA : LitBound A X) (hB : LitBound B X) : LitBound (A ++ B) X :=
  fun q c h => (List.mem_append.1 h).elim (hA q c) (hB q c)

lemma lit_fw (off : ℕ) : LitBound (fw off) 2 := by
  intro a c hop; unfold fw at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_evA (off : ℕ) : LitBound (evA off) 2 := by
  intro a c hop; unfold evA at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_evB (off : ℕ) : LitBound (evB off) 2 := by
  intro a c hop; unfold evB at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  repeat' rcases hop with h | hop
  all_goals first | (cases h <;> norm_num) | (cases hop <;> norm_num) | norm_num

lemma lit_ev (off : ℕ) : LitBound (ev off) 2 := by
  unfold ev; exact litBound_app (litBound_app (lit_evA off) (lit_fw _)) (lit_evB off)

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

lemma ev_run (k L : ℕ) (hL : 1 ≤ L) (ξ : Fin L → Fin (2 ^ k) → Bool) (z : EuclideanSpace ℝ (Fin (2 ^ k)))
    (nR nQ : ℕ) (hU : UsesBelow (ev 0) nR nQ) (Y RT bT : ℤ) (r : State) (hpc : r.core.pc = 1390)
    (hh : r.halted = false) (h46 : r.core.ptrs 46 = bT) (h200 : r.core.ptrs 200 = 0)
    (hL0 : r.integerMemory bT = L) (hd : r.integerMemory (bT + 1) = 2 ^ k)
    (hsg : ∀ (ℓ : Fin L) (r' : Fin (2 ^ k)),
      r.core.mem (bT + (-(2 ^ k : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ k + r'))) = signOf (ξ ℓ r'))
    (hz : ∀ r' : Fin (2 ^ k), r.core.mem (bT + (-1 - (r' : ℤ))) = z r')
    (hY2 : 2 ≤ Y) (hbP : ∀ q < nQ, |r.core.ptrs (200 + q)| ≤ Y)
    (hbI : ∀ z, |z| ≤ RT → |r.integerMemory (bT + z)| ≤ Y) (hR : Y * 2 ^ TE L k ≤ RT) :
    ∃ t', (run Q r detTape t').core.pc = 1550 ∧ (run Q r detTape t').halted = false ∧
      (run Q r detTape t').work = r.work + t' ∧ t' ≤ 2 * TE L k ∧
      (∀ (j : Fin (2 ^ k)) (ℓ : Fin L),
        (run Q r detTape t').core.mem (bT + ((j : ℤ) * L + ℓ)) = signedBlocks (sylvester k) L ξ j z ℓ) ∧
      (∀ y, -RT ≤ y → y < 0 → (run Q r detTape t').core.mem (bT + y) = r.core.mem (bT + y)) ∧
      (run Q r detTape t').integerMemory bT = L ∧ (run Q r detTape t').integerMemory (bT + 1) = 2 ^ k ∧
      (∀ y, RT < |y - bT| → (run Q r detTape t').core.mem y = r.core.mem y ∧
        (run Q r detTape t').integerMemory y = r.integerMemory y) ∧
      (∀ q < nQ, |(run Q r detTape t').core.ptrs (200 + q)| ≤ Y * 2 ^ TE L k) ∧
      (∀ z, |z| ≤ RT → |(run Q r detTape t').integerMemory (bT + z)| ≤ Y * 2 ^ TE L k) ∧
      (∀ x, x < 200 → x ≠ 50 → (run Q r detTape t').core.ptrs x = r.core.ptrs x) ∧
      (∀ x, x < 200 → (run Q r detTape t').core.regs x = r.core.regs x) := by
  have hY1 : (1 : ℤ) ≤ Y := by linarith
  have hTE : ((L * 2 ^ k : ℕ) : ℤ) < 2 ^ TE L k := by exact_mod_cast lt_two_pow_TE L k
  have hTR : (2 : ℤ) ^ TE L k ≤ RT := le_trans (by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) (TE L k)]) hR
  have hR1 : (1 : ℤ) ≤ RT := le_trans (by have := pow_pos (by norm_num : (0 : ℤ) < 2) (TE L k); omega) hTR
  set v := virt r 200 200 nQ bT RT with hv
  have hb : r.core.ptrs (RelocParams.base ⟨1390, 200, 200, 46, 50, 1550⟩) = bT := h46
  -- the virtual run of `ev`
  obtain ⟨t, ht, e1, e2, e3, eN, eI⟩ := ev_signed_frame (ev 0) 0 (emb_self _) k L hL ξ z v rfl rfl
    (by simp only [hv, virt]; split_ifs <;> simp [h200])
    (by rw [hv, virt_im r _ _ _ _ _ 0 (by norm_num; linarith), add_zero, hL0])
    (by rw [hv, virt_im r _ _ _ _ _ 1 (by norm_num; linarith), hd])
    (fun ℓ r' => by rw [hv, virt_mem]; exact hsg ℓ r') (fun r' => by rw [hv, virt_mem]; exact hz r')
  have hRt : Y * 2 ^ t ≤ RT := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ht)
    (by linarith)) hR
  -- the real run
  obtain ⟨t', hA, f1, f2, -, fP, fR⟩ := reloc_virt ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) Q nR nQ 2 Y RT t r
    (emb_trans hE (emb_ev_pre c0 Cb K Cp X3)) (by decide) (fun q _ => ⟨by show 200 + q ≠ 46; omega, by show 200 + q ≠ 50; omega⟩) hU
    (lit_ev 0) (by norm_num) hY2 hpc hh hbP (by rw [hb]; exact hbI) hRt (by rw [hb]; exact e1)
  rw [hb] at hA
  obtain ⟨aR, aQ, aB, aM, aI, aMo, aIo, aC, aW⟩ := hA
  simp only [virtFrame] at aM aI aMo aIo aW
  have hB := bounded_run (ev 0) detTape Y v (virt_bounded r _ _ _ _ _ Y (by linarith) hbP hbI)
    (fun q c h => le_trans (lit_ev 0 q c h) hY2) hY1 t
  have hYt : Y * 2 ^ t ≤ Y * 2 ^ TE L k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ht) (by linarith)
  have hw := run_work Q r detTape t' f2
  refine ⟨t', f1, f2, hw, ?_, fun j ℓ => ?_, fun y hy1 hy2 => ?_, ?_, ?_, fun y hy => ⟨aMo y hy, aIo y hy⟩,
    fun q hq => ?_, fun z hz => ?_, fun x hx h50 => fP x (fun q _ => by show x ≠ 200 + q; omega) h50,
    fun x hx => fR x (fun i _ => by show x ≠ 200 + i; omega)⟩
  · rw [hw, e2, virt_work] at aW; unfold TE; omega
  · have hj : (0 : ℤ) ≤ (j : ℤ) * L + ℓ := by positivity
    have hjl : (j : ℤ) * L + ℓ < ((L * 2 ^ k : ℕ) : ℤ) := by
      have : (j : ℕ) * L + ℓ < L * 2 ^ k := by
        have := j.isLt; have := ℓ.isLt
        calc (j : ℕ) * L + ℓ < (j : ℕ) * L + L := by omega
          _ = ((j : ℕ) + 1) * L := by ring
          _ ≤ 2 ^ k * L := Nat.mul_le_mul_right _ (by omega)
          _ = L * 2 ^ k := by ring
      exact_mod_cast this
    have := aM ((j : ℤ) * L + ℓ) (by rw [abs_of_nonneg hj]; linarith)
    rw [this, e3 j ℓ]
  · have := aM y (abs_le.2 ⟨hy1, by linarith⟩)
    rw [this, eN y hy2, hv, virt_mem]
  · have := aI 0 (by norm_num; linarith)
    rw [add_zero] at this
    rw [this, eI 0 (by norm_num), hv, virt_im r _ _ _ _ _ 0 (by norm_num; linarith), add_zero, hL0]
  · have := aI 1 (by norm_num; linarith)
    rw [this, eI 1 (by norm_num), hv, virt_im r _ _ _ _ _ 1 (by norm_num; linarith), hd]
  · rw [aQ q hq]; exact le_trans (hB.1 q) hYt
  · have := aI z hz
    rw [this]; exact le_trans (hB.2 z) hYt

end DetANN.Thm11

-- ===== T11_PreC =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP DetANN.Supplement.Thm32

lemma padZ_apply (k d : ℕ) (x : ℕ → ℝ) (r : Fin (2 ^ k)) : padZ k d x r = if (r : ℕ) < d then x r else 0 := rfl

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

set_option maxHeartbeats 1000000 in
/-- **Phase C, one point.** -/
lemma pointC (n d k L W16 M : ℕ) (hL : 1 ≤ L) (hM : M = W16 * L)
    (ξ : Fin L → Fin (2 ^ k) → Bool) (J : ℕ → ℕ → ℕ) (hJ : ∀ v < 2 ^ k, ∀ w < W16, J v w < 2 ^ k)
    (nR nQ : ℕ) (hU : UsesBelow (ev 0) nR nQ) (i : ℕ) (hi : i < n) (x : ℕ → ℝ)
    (rbB wB wLB bT RT b0 S Y : ℤ) (s : State) (hpc : s.core.pc = 1373) (hh : s.halted = false)
    (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2) (h3 : s.core.ptrs 3 = n)
    (h4 : s.core.ptrs 4 = d) (h5 : s.core.ptrs 5 = ((2 ^ k : ℕ) : ℤ)) (h8 : s.core.ptrs 8 = W16)
    (h9 : s.core.ptrs 9 = i) (h15 : s.core.ptrs 15 = rbB) (h36 : s.core.ptrs 36 = wB) (h40 : s.core.ptrs 40 = wLB)
    (h46 : s.core.ptrs 46 = bT) (h51 : s.core.ptrs 51 = L) (h52 : s.core.ptrs 52 = M)
    (h57 : s.core.ptrs 57 = b0) (h58 : s.core.ptrs 58 = S) (h60 : s.core.ptrs 60 = 1 + (i : ℤ) * M)
    (hrb : s.integerMemory (rbB + i) = 1 + (i : ℤ) * d)
    (hW : ∀ v < 2 ^ k, ∀ w < W16, s.integerMemory (wB + ((v * W16 + w : ℕ) : ℤ)) = J v w)
    (hLT : ∀ j : ℕ, j < 2 ^ k → s.integerMemory (wLB + (j : ℤ)) = (j : ℤ) * L)
    (hIL : s.integerMemory bT = L) (hId : s.integerMemory (bT + 1) = 2 ^ k)
    (hx : ∀ c < d, s.core.mem (1 + (i : ℤ) * d + c) = x c)
    (hsg : ∀ (ℓ : Fin L) (r' : Fin (2 ^ k)),
      s.core.mem (bT + (-(2 ^ k : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ k + r'))) = signOf (ξ ℓ r'))
    (hY2 : 2 ≤ Y) (hbP : ∀ q < nQ, |s.core.ptrs (200 + q)| ≤ Y)
    (hbI : ∀ z, |z| ≤ RT → |s.integerMemory (bT + z)| ≤ Y) (hR : Y * 2 ^ TE L k ≤ RT)
    (hg1 : 1 + ((n * d : ℕ) : ℤ) ≤ bT - RT) (hg3 : bT + RT < b0) (hg4 : 1 + ((n * M : ℕ) : ℤ) ≤ S)
    (hg5 : wB + ((2 ^ k * W16 : ℕ) : ℤ) ≤ bT - RT) (hg6 : wLB + ((2 ^ k : ℕ) : ℤ) ≤ bT - RT) :
    ∃ u, u ≤ 13 + 11 * 2 ^ k + 2 * TE L k + 2 ^ k * (7 + W16 * (10 + 7 * L)) ∧
      (run Q s detTape u).core.pc = 1373 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 9 = ((i + 1 : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 60 = 1 + (i : ℤ) * M + M ∧
      (∀ y, y < 200 → y ∉ CP → (run Q s detTape u).core.ptrs y = s.core.ptrs y) ∧
      (∀ y, y < 200 → y ≠ 12 → (run Q s detTape u).core.regs y = s.core.regs y) ∧
      (∀ v : ℕ, v < 2 ^ k → ∀ w : ℕ, w < W16 → ∀ l : ℕ, l < L →
        (run Q s detTape u).core.mem (b0 + (v : ℤ) * S + (1 + (i : ℤ) * M) + ((w * L + l : ℕ) : ℤ)) =
          sbN k L ξ (padZ k d x) (J v w) l) ∧
      (∀ z, ¬ (bT - RT ≤ z ∧ z ≤ bT + RT) → ¬ SvReg b0 S (1 + (i : ℤ) * M) (W16 * L) (2 ^ k) z →
        (run Q s detTape u).core.mem z = s.core.mem z) ∧
      (∀ z, ¬ (bT - RT ≤ z ∧ z ≤ bT + RT) → (run Q s detTape u).integerMemory z = s.integerMemory z) ∧
      (∀ y, -RT ≤ y → y < -((2 ^ k : ℕ) : ℤ) → (run Q s detTape u).core.mem (bT + y) = s.core.mem (bT + y)) ∧
      (∀ c : ℕ, c < 2 ^ k → (run Q s detTape u).core.mem (bT + (-1 - (c : ℤ))) = if c < d then x c else 0) ∧
      (run Q s detTape u).integerMemory bT = L ∧ (run Q s detTape u).integerMemory (bT + 1) = 2 ^ k ∧
      (∀ q < nQ, |(run Q s detTape u).core.ptrs (200 + q)| ≤ Y * 2 ^ TE L k) ∧
      (∀ z, |z| ≤ RT → |(run Q s detTape u).integerMemory (bT + z)| ≤ Y * 2 ^ TE L k) := by
  have hY1 : (1 : ℤ) ≤ Y := by (first | omega | linarith)
  have hTE : ((L * 2 ^ k : ℕ) : ℤ) < 2 ^ TE L k := by exact_mod_cast lt_two_pow_TE L k
  have hTR : (2 : ℤ) ^ TE L k ≤ RT := le_trans (le_mul_of_one_le_left (pow_pos (by norm_num : (0 : ℤ) < 2) (TE L k)).le hY1) hR
  have hdpL : ((2 ^ k * L : ℕ) : ℤ) ≤ RT := by
    have : ((2 ^ k * L : ℕ) : ℤ) = ((L * 2 ^ k : ℕ) : ℤ) := by push_cast; ring
    (first | omega | linarith)
  have hdpR : ((2 ^ k : ℕ) : ℤ) ≤ RT := by
    have : ((2 ^ k : ℕ) : ℤ) ≤ ((2 ^ k * L : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_right _ hL
    (first | omega | linarith)
  have hid : ((i * d : ℕ) : ℤ) + d ≤ ((n * d : ℕ) : ℤ) := by
    have h := Nat.mul_le_mul_right d (show i + 1 ≤ n from hi)
    rw [add_mul, one_mul] at h; exact_mod_cast h
  have hiM : (i : ℤ) * M + M ≤ ((n * M : ℕ) : ℤ) := by
    have h := Nat.mul_le_mul_right M (show i + 1 ≤ n from hi)
    rw [add_mul, one_mul] at h; exact_mod_cast h
  have hiM0 : (0 : ℤ) ≤ (i : ℤ) * M := by positivity
  -- 1. the row of point i
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := pi_head Q c0 Cb K Cp X3 hE (1 + (i : ℤ) * d) s hpc hh
    h0 h1 h2 (by rw [h15, h9]; exact hrb) (by rw [h9, h3]; exact_mod_cast hi)
  set s1 := run Q s detTape 4 with hs1
  -- 2. the query cells
  obtain ⟨u2, hu2, b1, b2, b3, b4, bC, bF⟩ := qc_loop Q c0 Cb K Cp X3 hE d (2 ^ k) (1 + (i : ℤ) * d) bT x s1
    ((a6 0 (by decide) (by decide) (by decide)).trans h0) ((a6 1 (by decide) (by decide) (by decide)).trans h1)
    ((a6 2 (by decide) (by decide) (by decide)).trans h2) ((a6 4 (by decide) (by decide) (by decide)).trans h4)
    ((a6 5 (by decide) (by decide) (by decide)).trans h5) ((a6 46 (by decide) (by decide) (by decide)).trans h46) a5
    (fun c hc => by rw [a8]; exact hx c hc)
    (fun c hc => Or.inl (by
      have : (c : ℤ) < d := by exact_mod_cast hc
      have : ((i * d : ℕ) : ℤ) = (i : ℤ) * d := by push_cast; ring
      (first | omega | linarith)))
    (2 ^ k) 0 s1 (by omega) (by rw [a4]; simp) (fun c' h => absurd h (by omega)) (f11_refl _ _ _ _ _) a1 a2
  set s2 := run Q s1 detTape u2 with hs2
  have P2 : ∀ y, y ≠ 20 → y ≠ 38 → y ≠ 48 → s2.core.ptrs y = s.core.ptrs y := fun y a b c => by
    rw [bF.1 y (by simp [a, b]), a6 y a b c]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, _⟩ := qc_exit Q c0 Cb K Cp X3 hE s2 b1 b2
    ((P2 0 (by decide) (by decide) (by decide)).trans h0) ((P2 1 (by decide) (by decide) (by decide)).trans h1)
    ((P2 2 (by decide) (by decide) (by decide)).trans h2)
    (by rw [b4, P2 5 (by decide) (by decide) (by decide), h5])
  set s3 := run Q s2 detTape 2 with hs3
  have P3 : ∀ y, y ≠ 20 → y ≠ 38 → y ≠ 48 → y ≠ 200 → s3.core.ptrs y = s.core.ptrs y := fun y a b c e => by
    rw [c4 y e, P2 y a b c]
  have M3 : ∀ z, ¬ (bT - (2 ^ k) ≤ z ∧ z < bT) → s3.core.mem z = s.core.mem z := fun z hz => by
    rw [c6, bF.2.2.1 z hz, a8]
  have I3 : s3.integerMemory = s.integerMemory := by
    funext z; rw [c7, bF.2.2.2 z id, a9]
  -- 3. the relocated ev
  obtain ⟨t4, e1, e2, e3, e4, eO, eN, eIL, eId, eOut, eP, eI, eFp, eFr⟩ := ev_run Q c0 Cb K Cp X3 hE k L hL ξ
    (padZ k d x) nR nQ hU Y RT bT s3 c1 c2
    ((P3 46 (by decide) (by decide) (by decide) (by decide)).trans h46) c3 (by rw [I3, hIL]) (by rw [I3, hId])
    (fun ℓ r' => by
      have : (0 : ℤ) ≤ (ℓ : ℤ) * 2 ^ k + r' := by positivity
      rw [M3 _ (by rintro ⟨h6, -⟩; push_cast at h6; (first | omega | linarith))]; exact hsg ℓ r')
    (fun r' => by rw [c6, bC r' r'.isLt, padZ_apply])
    hY2 (fun q hq => by
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · rw [c3]; simp; (first | omega | linarith)
      · rw [P3 _ (by omega) (by omega) (by omega) (by omega)]; exact hbP q hq)
    (fun z hz => by rw [I3]; exact hbI z hz) hR
  set s4 := run Q s3 detTape t4 with hs4
  have P4 : ∀ y, y < 200 → y ∉ ({20, 38, 48, 50} : Finset ℕ) → s4.core.ptrs y = s.core.ptrs y := fun y hy hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [eFp y hy hn.2.2.2, P3 y hn.1 hn.2.1 hn.2.2.1 (by omega)]
  -- 4. the scatter
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, _⟩ := sv_init Q c0 Cb K Cp X3 hE s4 e1 e2
    ((P4 0 (by norm_num) (by decide)).trans h0) ((P4 1 (by norm_num) (by decide)).trans h1)
    ((P4 2 (by norm_num) (by decide)).trans h2)
  set s5 := run Q s4 detTape 3 with hs5
  have P5 : ∀ y, y < 200 → y ∉ ({20, 23, 37, 38, 48, 50, 59} : Finset ℕ) → s5.core.ptrs y = s.core.ptrs y :=
    fun y hy hn => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [f6 y hn.2.1 hn.2.2.1 hn.2.2.2.2.2.2, P4 y hy (by simp [hn.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1])]
  have hout : ∀ j < (2 ^ k), ∀ l < L, s5.core.mem (bT + ((j * L + l : ℕ) : ℤ)) = sbN k L ξ (padZ k d x) j l := by
    intro j hj l hl
    have := eO ⟨j, hj⟩ ⟨l, hl⟩
    rw [f8, show bT + ((j * L + l : ℕ) : ℤ) = bT + (((⟨j, hj⟩ : Fin (2 ^ k)) : ℕ) * (L : ℤ) +
      ((⟨l, hl⟩ : Fin L) : ℕ)) by push_cast; ring, this, sbN, dif_pos ⟨hj, hl⟩]
  obtain ⟨u6, hu6, g1, g2, g3, g4, g5, g6, gC, gF⟩ := sv_loop Q c0 Cb K Cp X3 hE L W16 (2 ^ k) J hJ bT wLB wB b0 S
    (1 + (i : ℤ) * M) (sbN k L ξ (padZ k d x)) s5
    ((P5 0 (by norm_num) (by decide)).trans h0) ((P5 1 (by norm_num) (by decide)).trans h1)
    ((P5 2 (by norm_num) (by decide)).trans h2) ((P5 5 (by norm_num) (by decide)).trans h5)
    ((P5 8 (by norm_num) (by decide)).trans h8) ((P5 40 (by norm_num) (by decide)).trans h40)
    ((P5 46 (by norm_num) (by decide)).trans h46) ((P5 51 (by norm_num) (by decide)).trans h51)
    ((P5 58 (by norm_num) (by decide)).trans h58) ((P5 60 (by norm_num) (by decide)).trans h60)
    (fun v hv w hw => by
      have hvw : v * W16 + w < (2 ^ k) * W16 := by
        have : (v + 1) * W16 ≤ (2 ^ k) * W16 := Nat.mul_le_mul_right _ hv
        rw [add_mul, one_mul] at this; omega
      have hz : ((v * W16 + w : ℕ) : ℤ) < ((2 ^ k * W16 : ℕ) : ℤ) := by exact_mod_cast hvw
      have h0' : (0 : ℤ) ≤ ((v * W16 + w : ℕ) : ℤ) := by positivity
      have hfar : RT < |wB + ((v * W16 + w : ℕ) : ℤ) - bT| := by
        rw [abs_sub_comm, abs_of_pos (by (first | omega | linarith))]; (first | omega | linarith)
      rw [f9, (eOut _ hfar).2, I3]
      exact hW v hv w hw)
    (fun j hj => by
      have hz : (j : ℤ) < (2 ^ k) := by exact_mod_cast hj
      have h0' : (0 : ℤ) ≤ j := by positivity
      have hg6' : wLB + ((2 ^ k) : ℤ) ≤ bT - RT := by push_cast at hg6; exact hg6
      have hfar : RT < |wLB + (j : ℤ) - bT| := by
        rw [abs_sub_comm, abs_of_pos (by (first | omega | linarith))]; (first | omega | linarith)
      rw [f9, (eOut _ hfar).2, I3]
      exact hLT j hj)
    hout (by (first | omega | linarith)) (by rw [hM] at hg4 hiM ⊢; push_cast at hg4 hiM ⊢; (first | omega | linarith)) (by (first | omega | linarith))
    (2 ^ k) 0 s5 (by omega) (by rw [f3]; simp) (by rw [f5, P4 57 (by norm_num) (by decide), h57]; simp)
    (by rw [f4, P4 36 (by norm_num) (by decide), h36]; simp) (fun v' h => absurd h (by omega))
    (f11_refl _ _ _ _ _) f1 f2
  set s6 := run Q s5 detTape u6 with hs6
  have P6 : ∀ y, y < 200 → y ∉ ({20, 23, 33, 37, 38, 48, 49, 50, 59, 61} : Finset ℕ) →
      s6.core.ptrs y = s.core.ptrs y := fun y hy hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [gF.1 y (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
      P5 y hy (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega)]
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, _⟩ := sv_exit Q c0 Cb K Cp X3 hE s6 g1 g2
    ((P6 0 (by norm_num) (by decide)).trans h0) ((P6 1 (by norm_num) (by decide)).trans h1)
    ((P6 2 (by norm_num) (by decide)).trans h2) (by rw [g4, P6 5 (by norm_num) (by decide), h5])
  -- the window and the data region are apart
  have hSv : ∀ z, SvReg b0 S (1 + (i : ℤ) * M) (W16 * L) (2 ^ k) z → bT + RT < z := by
    rintro z ⟨v, -, hz, -⟩
    have : (0 : ℤ) ≤ (v : ℤ) * S := by
      have : (0 : ℤ) ≤ S := by have : (0 : ℤ) ≤ ((n * M : ℕ) : ℤ) := by positivity
                               (first | omega | linarith)
      positivity
    (first | omega | linarith)
  refine ⟨4 + u2 + 2 + t4 + 3 + u6 + 4, ?_, ?_⟩
  · have : u2 ≤ (2 ^ k) * 11 := hu2
    have : u6 ≤ (2 ^ k) * (7 + W16 * (10 + 7 * L)) := hu6
    omega
  rw [run_add, run_add, run_add, run_add, run_add, run_add, ← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6]
  refine ⟨k1, k2, by rw [k9, g3, f10, e3, c8, b3, a10]; ring, ?_, ?_, fun y hy hn => ?_, fun y hy h12 => ?_,
    fun v hv w hw l hl => ?_, fun z hz1 hz2 => ?_, fun z hz => ?_, fun y hy1 hy2 => ?_, fun c hc => ?_, ?_, ?_,
    fun q hq => ?_, fun z hz => ?_⟩
  · rw [k3, P6 9 (by norm_num) (by decide), h9]; push_cast; ring
  · rw [k4, P6 60 (by norm_num) (by decide), P6 52 (by norm_num) (by decide), h60, h52]
  · simp only [CP, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [k5 y hn.1 hn.2.2.2.2.2.2.2.2.2.2.1, P6 y hy (by simp [hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1,
      hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.1,
      hn.2.2.2.2.2.2.2.2.2.2.2])]
  · rw [k6, gF.2.1 y (by simp [h12]), f7, eFr y hy, c5, bF.2.1 y (by simp [h12]), a7]
  · rw [k7]; exact gC v hv w hw l hl
  · have hout' : RT < |z - bT| := by
      rw [lt_abs]; by_contra hc; push_neg at hc; exact hz1 ⟨by linarith [hc.2], by linarith [hc.1]⟩
    have hdpR' : (2 : ℤ) ^ k ≤ RT := by push_cast at hdpR; exact hdpR
    rw [k7, gF.2.2.1 z hz2, f8, (eOut z hout').1, M3 z (by rintro ⟨h6, h7⟩; exact hz1 ⟨by (first | omega | linarith), by (first | omega | linarith)⟩)]
  · have hout' : RT < |z - bT| := by
      rw [lt_abs]; by_contra hc; push_neg at hc; exact hz ⟨by linarith [hc.2], by linarith [hc.1]⟩
    rw [k8, gF.2.2.2 z id, f9, (eOut z hout').2, I3]
  · have hy0 : y < 0 := by have : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by positivity
                           (first | omega | linarith)
    rw [k7, gF.2.2.1 _ (fun h => by have := hSv _ h; (first | omega | linarith)), f8, eN y hy1 hy0,
      M3 _ (by rintro ⟨h6, -⟩; push_cast at hy2 h6; (first | omega | linarith))]
  · have hcz : (c : ℤ) < (2 ^ k) := by exact_mod_cast hc
    rw [k7, gF.2.2.1 _ (fun h => by have := hSv _ h; (first | omega | linarith)), f8,
      eN _ (by push_cast at hdpR hcz ⊢; (first | omega | linarith)) (by (first | omega | linarith)), c6, bC c hc]
  · rw [k8, gF.2.2.2 _ id, f9, eIL]
  · rw [k8, gF.2.2.2 _ id, f9, eId]
  · rw [k5 _ (by omega) (by omega), gF.1 _ (by simp; omega), f6 _ (by omega) (by omega) (by omega)]; exact eP q hq
  · rw [k8, gF.2.2.2 _ id, f9]; exact eI z hz

omit hE in
/-- Different points occupy disjoint cells of the windows `W_v`. -/
lemma svreg_disj (b0 S : ℤ) (M n dp : ℕ) (hS : 1 + ((n * M : ℕ) : ℤ) ≤ S) (i i' : ℕ) (hi : i < n) (hi' : i' < n)
    (hne : i' ≠ i) (v : ℕ) (c : ℤ) (hc0 : 0 ≤ c) (hc : c < M) :
    ¬ SvReg b0 S (1 + (i : ℤ) * M) M dp (b0 + (v : ℤ) * S + (1 + (i' : ℤ) * M) + c) := by
  rintro ⟨v2, -, h1, h2⟩
  have hM0 : (0 : ℤ) ≤ M := by positivity
  have hnM : ((n * M : ℕ) : ℤ) = (n : ℤ) * M := by push_cast; ring
  have hi1 : (i : ℤ) * M + M ≤ (n : ℤ) * M := by
    have := mul_le_mul_of_nonneg_right (show (i : ℤ) + 1 ≤ n by exact_mod_cast hi) hM0; (first | omega | linarith)
  have hi1' : (i' : ℤ) * M + M ≤ (n : ℤ) * M := by
    have := mul_le_mul_of_nonneg_right (show (i' : ℤ) + 1 ≤ n by exact_mod_cast hi') hM0; (first | omega | linarith)
  have hiM : (0 : ℤ) ≤ (i : ℤ) * M := by positivity
  have hi'M : (0 : ℤ) ≤ (i' : ℤ) * M := by positivity
  have hS0 : (0 : ℤ) ≤ S := by have : (0 : ℤ) ≤ (n : ℤ) * M := by positivity
                               (first | omega | linarith)
  rcases lt_trichotomy v v2 with h | rfl | h
  · have : (v : ℤ) * S + S ≤ v2 * S := by
      have := mul_le_mul_of_nonneg_right (show (v : ℤ) + 1 ≤ v2 by exact_mod_cast h) hS0; (first | omega | linarith)
    (first | omega | linarith)
  · rcases lt_or_gt_of_ne hne with h' | h'
    · have := mul_le_mul_of_nonneg_right (show (i' : ℤ) + 1 ≤ i by exact_mod_cast h') hM0; (first | omega | linarith)
    · have := mul_le_mul_of_nonneg_right (show (i : ℤ) + 1 ≤ i' by exact_mod_cast h') hM0; (first | omega | linarith)
  · have : (v2 : ℤ) * S + S ≤ v * S := by
      have := mul_le_mul_of_nonneg_right (show (v2 : ℤ) + 1 ≤ v by exact_mod_cast h) hS0; (first | omega | linarith)
    (first | omega | linarith)

end DetANN.Thm11

-- ===== T11_PreC2 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP DetANN.Supplement.Thm32

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

set_option maxHeartbeats 1000000 in
/-- **Phase C.** -/
lemma outer_pre_phase_c (n d k L W16 M : ℕ) (hL : 1 ≤ L) (hM : M = W16 * L)
    (ξ : Fin L → Fin (2 ^ k) → Bool) (J : ℕ → ℕ → ℕ) (hJ : ∀ v < 2 ^ k, ∀ w < W16, J v w < 2 ^ k)
    (nR nQ : ℕ) (hU : UsesBelow (ev 0) nR nQ) (x : ℕ → ℕ → ℝ)
    (rbB wB wLB bT RT b0 S Y0 : ℤ) (s : State) (hpc : s.core.pc = 1373) (hh : s.halted = false)
    (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2) (h3 : s.core.ptrs 3 = n)
    (h4 : s.core.ptrs 4 = d) (h5 : s.core.ptrs 5 = ((2 ^ k : ℕ) : ℤ)) (h8 : s.core.ptrs 8 = W16)
    (h9 : s.core.ptrs 9 = 0) (h15 : s.core.ptrs 15 = rbB) (h36 : s.core.ptrs 36 = wB)
    (h40 : s.core.ptrs 40 = wLB) (h46 : s.core.ptrs 46 = bT) (h51 : s.core.ptrs 51 = L)
    (h52 : s.core.ptrs 52 = M) (h57 : s.core.ptrs 57 = b0) (h58 : s.core.ptrs 58 = S) (h60 : s.core.ptrs 60 = 1)
    (hrb : ∀ i : ℕ, i < n → s.integerMemory (rbB + i) = 1 + (i : ℤ) * d)
    (hW : ∀ v < 2 ^ k, ∀ w < W16, s.integerMemory (wB + ((v * W16 + w : ℕ) : ℤ)) = J v w)
    (hLT : ∀ j : ℕ, j < 2 ^ k → s.integerMemory (wLB + (j : ℤ)) = (j : ℤ) * L)
    (hIL : s.integerMemory bT = L) (hId : s.integerMemory (bT + 1) = 2 ^ k)
    (hx : ∀ i : ℕ, i < n → ∀ c < d, s.core.mem (1 + (i : ℤ) * d + c) = x i c)
    (hsg : ∀ (ℓ : Fin L) (r' : Fin (2 ^ k)),
      s.core.mem (bT + (-(2 ^ k : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ k + r'))) = signOf (ξ ℓ r'))
    (hY2 : 2 ≤ Y0) (hbP : ∀ q < nQ, |s.core.ptrs (200 + q)| ≤ Y0)
    (hbI : ∀ z, |z| ≤ RT → |s.integerMemory (bT + z)| ≤ Y0) (hR : Y0 * 2 ^ (n * TE L k) ≤ RT)
    (hg1 : 1 + ((n * d : ℕ) : ℤ) ≤ bT - RT) (hg3 : bT + RT < b0) (hg4 : 1 + ((n * M : ℕ) : ℤ) ≤ S)
    (hg5 : wB + ((2 ^ k * W16 : ℕ) : ℤ) ≤ bT - RT) (hg6 : wLB + ((2 ^ k : ℕ) : ℤ) ≤ bT - RT)
    (hg7 : rbB + (n : ℤ) ≤ bT - RT) :
    ∃ u, u ≤ n * Bpt k L W16 + 1 ∧ (run Q s detTape u).core.pc = 1578 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (∀ y, y < 200 → y ∉ CP → (run Q s detTape u).core.ptrs y = s.core.ptrs y) ∧
      (∀ y, y < 200 → y ≠ 12 → (run Q s detTape u).core.regs y = s.core.regs y) ∧
      (∀ i : ℕ, i < n → ∀ v : ℕ, v < 2 ^ k → ∀ w : ℕ, w < W16 → ∀ l : ℕ, l < L →
        (run Q s detTape u).core.mem (b0 + (v : ℤ) * S + (1 + (i : ℤ) * M) + ((w * L + l : ℕ) : ℤ)) =
          sbN k L ξ (padZ k d (x i)) (J v w) l) ∧
      (∀ z, ¬ (bT - RT ≤ z ∧ z ≤ bT + RT) → ¬ SvAll b0 S M (2 ^ k) n z →
        (run Q s detTape u).core.mem z = s.core.mem z) ∧
      (∀ z, ¬ (bT - RT ≤ z ∧ z ≤ bT + RT) → (run Q s detTape u).integerMemory z = s.integerMemory z) ∧
      (∀ y, -RT ≤ y → y < -((2 ^ k : ℕ) : ℤ) → (run Q s detTape u).core.mem (bT + y) = s.core.mem (bT + y)) ∧
      (∀ c : ℕ, d ≤ c → c < 2 ^ k → 0 < n → (run Q s detTape u).core.mem (bT + (-1 - (c : ℤ))) = 0) ∧
      (run Q s detTape u).integerMemory bT = L ∧ (run Q s detTape u).integerMemory (bT + 1) = 2 ^ k ∧
      (∀ q < nQ, |(run Q s detTape u).core.ptrs (200 + q)| ≤ Y0 * 2 ^ (n * TE L k)) ∧
      (∀ z, |z| ≤ RT → |(run Q s detTape u).integerMemory (bT + z)| ≤ Y0 * 2 ^ (n * TE L k)) := by
  subst hM
  have hTE : ((L * 2 ^ k : ℕ) : ℤ) < 2 ^ TE L k := by exact_mod_cast lt_two_pow_TE L k
  have hpowY : ∀ i : ℕ, Y0 ≤ Y0 * 2 ^ (i * TE L k) := fun i =>
    le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
  have hYn : ∀ i : ℕ, i ≤ n → Y0 * 2 ^ (i * TE L k) ≤ RT := fun i hi =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hi))
      (by linarith)) hR
  -- the invariant of the point loop
  let Inv : ℕ → State → Prop := fun i st =>
    st.core.ptrs 9 = (i : ℤ) ∧ st.core.ptrs 60 = 1 + (i : ℤ) * ((W16 * L : ℕ) : ℤ) ∧
    (∀ y, y < 200 → y ∉ CP → st.core.ptrs y = s.core.ptrs y) ∧
    (∀ y, y < 200 → y ≠ 12 → st.core.regs y = s.core.regs y) ∧
    (∀ i' : ℕ, i' < i → ∀ v : ℕ, v < 2 ^ k → ∀ w : ℕ, w < W16 → ∀ l : ℕ, l < L →
      st.core.mem (b0 + (v : ℤ) * S + (1 + (i' : ℤ) * ((W16 * L : ℕ) : ℤ)) + ((w * L + l : ℕ) : ℤ)) =
        sbN k L ξ (padZ k d (x i')) (J v w) l) ∧
    (∀ z, ¬ (bT - RT ≤ z ∧ z ≤ bT + RT) → ¬ SvAll b0 S (W16 * L) (2 ^ k) i z → st.core.mem z = s.core.mem z) ∧
    (∀ z, ¬ (bT - RT ≤ z ∧ z ≤ bT + RT) → st.integerMemory z = s.integerMemory z) ∧
    (∀ y, -RT ≤ y → y < -((2 ^ k : ℕ) : ℤ) → st.core.mem (bT + y) = s.core.mem (bT + y)) ∧
    (∀ c : ℕ, d ≤ c → c < 2 ^ k → 0 < i → st.core.mem (bT + (-1 - (c : ℤ))) = 0) ∧
    st.integerMemory bT = L ∧ st.integerMemory (bT + 1) = 2 ^ k ∧
    (∀ q < nQ, |st.core.ptrs (200 + q)| ≤ Y0 * 2 ^ (i * TE L k)) ∧
    (∀ z, |z| ≤ RT → |st.integerMemory (bT + z)| ≤ Y0 * 2 ^ (i * TE L k))
  have hInv0 : Inv 0 s := ⟨by rw [h9]; simp, by rw [h60]; simp, fun y _ _ => rfl, fun y _ _ => rfl,
    fun i' h => absurd h (by omega), fun z _ _ => rfl, fun z _ => rfl, fun y _ _ => rfl,
    fun c _ _ h => absurd h (by omega), hIL, hId, fun q hq => by simpa using hbP q hq,
    fun z hz => by simpa using hbI z hz⟩
  obtain ⟨u1, hu1, a1, a2, a3, aI⟩ := loop11 (Q := Q) (H := 1373) Inv n (Bpt k L W16)
    (fun i st hi iv hpc' hh' => by
      obtain ⟨i9, i60, iP, iR, iD, iM, iIM, iN, -, iL, iLd, iBP, iBI⟩ := iv
      have e : ∀ y, y < 200 → y ∉ CP → st.core.ptrs y = s.core.ptrs y := iP
      have hRT0 : (0 : ℤ) ≤ RT := by
        have := hYn 0 (by omega); have := hpowY 0; linarith
      have hLk : ((L + 1) * 2 ^ k : ℕ) ≤ (2 : ℤ) * 2 ^ TE L k := by
        have h2k : ((2 ^ k : ℕ) : ℤ) ≤ ((L * 2 ^ k : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hL
        push_cast at hTE h2k ⊢; linarith only [hTE, h2k]
      have hrb' : st.integerMemory (rbB + i) = 1 + (i : ℤ) * d := by
        have : (i : ℤ) < n := by exact_mod_cast hi
        rw [iIM _ (by rintro ⟨h6, -⟩; linarith)]; exact hrb i hi
      obtain ⟨u, hu, p1, p2, p3, p4, p5, pP, pR, pD, pM, pIM, pN, pQ, pL, pLd, pBP, pBI⟩ :=
        pointC Q c0 Cb K Cp X3 hE n d k L W16 (W16 * L) hL rfl ξ J hJ nR nQ hU i hi (x i) rbB wB wLB bT RT b0 S
          (Y0 * 2 ^ (i * TE L k)) st hpc' hh'
          ((e 0 (by norm_num) (by decide)).trans h0) ((e 1 (by norm_num) (by decide)).trans h1)
          ((e 2 (by norm_num) (by decide)).trans h2) ((e 3 (by norm_num) (by decide)).trans h3)
          ((e 4 (by norm_num) (by decide)).trans h4) ((e 5 (by norm_num) (by decide)).trans h5)
          ((e 8 (by norm_num) (by decide)).trans h8) i9 ((e 15 (by norm_num) (by decide)).trans h15)
          ((e 36 (by norm_num) (by decide)).trans h36) ((e 40 (by norm_num) (by decide)).trans h40)
          ((e 46 (by norm_num) (by decide)).trans h46) ((e 51 (by norm_num) (by decide)).trans h51)
          ((e 52 (by norm_num) (by decide)).trans h52) ((e 57 (by norm_num) (by decide)).trans h57)
          ((e 58 (by norm_num) (by decide)).trans h58) i60
          hrb'
          (fun v hv w hw => by
            have hz : ((v * W16 + w : ℕ) : ℤ) < ((2 ^ k * W16 : ℕ) : ℤ) := by
              have : (v + 1) * W16 ≤ 2 ^ k * W16 := Nat.mul_le_mul_right _ hv
              rw [add_mul, one_mul] at this; exact_mod_cast (by omega : v * W16 + w < 2 ^ k * W16)
            rw [iIM _ (by rintro ⟨h6, -⟩; linarith)]; exact hW v hv w hw)
          (fun j hj => by
            have hz : (j : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hj
            rw [iIM _ (by rintro ⟨h6, -⟩; linarith)]; exact hLT j hj) iL iLd
          (fun c hc => by
            have hc' : (c : ℤ) < d := by exact_mod_cast hc
            have hid : ((i * d : ℕ) : ℤ) + d ≤ ((n * d : ℕ) : ℤ) := by
              have h := Nat.mul_le_mul_right d (show i + 1 ≤ n from hi)
              rw [add_mul, one_mul] at h; exact_mod_cast h
            have hid' : ((i * d : ℕ) : ℤ) = (i : ℤ) * d := by push_cast; ring
            have hc0 : (0 : ℤ) ≤ c := by positivity
            have hi0 : (0 : ℤ) ≤ (i : ℤ) * d := by positivity
            rw [iM _ (by rintro ⟨h6, -⟩; linarith) (by
              rintro ⟨i', -, v, -, h6, -⟩
              have : (0 : ℤ) ≤ (v : ℤ) * S := by
                have : (0 : ℤ) ≤ S := by have : (0 : ℤ) ≤ ((n * (W16 * L) : ℕ) : ℤ) := by positivity
                                         linarith
                positivity
              have : (0 : ℤ) ≤ (i' : ℤ) * ((W16 * L : ℕ) : ℤ) := by positivity
              linarith)]
            exact hx i hi c hc)
          (fun ℓ r' => by
            have h1' : (0 : ℤ) ≤ (ℓ : ℤ) * 2 ^ k + r' := by positivity
            have h2' : (ℓ : ℤ) * 2 ^ k + r' < (L : ℤ) * 2 ^ k := by
              have := ℓ.isLt; have := r'.isLt
              have : (ℓ : ℕ) * 2 ^ k + r' < L * 2 ^ k := by
                have : ((ℓ : ℕ) + 1) * 2 ^ k ≤ L * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
                rw [add_mul, one_mul] at this; omega
              exact_mod_cast this
            have hYi := hpowY i
            have hRi := hYn (i + 1) hi
            have h2T : (2 : ℤ) * 2 ^ TE L k ≤ RT := by
              rw [show (i + 1) * TE L k = i * TE L k + TE L k by ring, pow_add, ← mul_assoc] at hRi
              have h2Y := mul_le_mul_of_nonneg_right (hY2.trans hYi) (pow_pos (by norm_num : (0 : ℤ) < 2) (TE L k)).le
              linarith only [h2Y, hRi]
            rw [iN _ (by push_cast at hLk ⊢; linarith only [h1', h2', hLk, h2T]) (by push_cast; linarith)]; exact hsg ℓ r')
          (by linarith [hpowY i]) iBP iBI
          (by rw [mul_assoc, ← pow_add, show i * TE L k + TE L k = (i + 1) * TE L k by ring]; exact hYn (i + 1) hi)
          hg1 hg3 (by simpa using hg4) hg5 hg6
      refine ⟨u, hu, p1, p2, p3, ⟨by rw [p4], by rw [p5]; push_cast; ring,
        fun y hy hn => by rw [pP y hy hn, iP y hy hn], fun y hy h12 => by rw [pR y hy h12, iR y hy h12],
        fun i' hi' v hv w hw l hl => ?_, fun z hz1 hz2 => ?_, fun z hz => by rw [pIM z hz, iIM z hz],
        fun y hy1 hy2 => by rw [pN y hy1 hy2, iN y hy1 hy2], fun c hc1 hc2 _ => by rw [pQ c hc2, if_neg (by omega)],
        pL, pLd, fun q hq => by
          rw [show (i + 1) * TE L k = i * TE L k + TE L k by ring, pow_add, ← mul_assoc]; exact pBP q hq,
        fun z hz => by
          rw [show (i + 1) * TE L k = i * TE L k + TE L k by ring, pow_add, ← mul_assoc]; exact pBI z hz⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
        · have hc0 : (0 : ℤ) ≤ ((w * L + l : ℕ) : ℤ) := by positivity
          have hc1 : ((w * L + l : ℕ) : ℤ) < ((W16 * L : ℕ) : ℤ) := by
            have : (w + 1) * L ≤ W16 * L := Nat.mul_le_mul_right _ hw
            rw [add_mul, one_mul] at this; exact_mod_cast (by omega : w * L + l < W16 * L)
          have hvS : (0 : ℤ) ≤ (v : ℤ) * S := by
            have : (0 : ℤ) ≤ S := by have : (0 : ℤ) ≤ ((n * (W16 * L) : ℕ) : ℤ) := by positivity
                                     linarith
            positivity
          have hi'M : (0 : ℤ) ≤ (i' : ℤ) * ((W16 * L : ℕ) : ℤ) := by positivity
          rw [pM _ (by rintro ⟨-, h7⟩; linarith)
            (svreg_disj b0 S (W16 * L) n (2 ^ k) (by simpa using hg4) i i' hi (by omega) (by omega) v _ hc0 hc1)]
          exact iD i' hi' v hv w hw l hl
        · exact pD v hv w hw l hl
      · have hz3 : ¬ SvReg b0 S (1 + (i : ℤ) * ((W16 * L : ℕ) : ℤ)) (W16 * L) (2 ^ k) z :=
          fun h => hz2 ⟨i, by omega, h⟩
        rw [pM z hz1 (by simpa using hz3), iM z hz1 (fun ⟨i', hi', h⟩ => hz2 ⟨i', by omega, h⟩)])
    n 0 s (by omega) hInv0 hpc hh
  obtain ⟨i9, i60, iP, iR, iD, iM, iIM, iN, iQ, iL, iLd, iBP, iBI⟩ := aI
  set s1 := run Q s detTape u1 with hs1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, _⟩ := pi_exit Q c0 Cb K Cp X3 hE s1 a1 a2
    ((iP 0 (by norm_num) (by decide)).trans h0) ((iP 1 (by norm_num) (by decide)).trans h1)
    ((iP 2 (by norm_num) (by decide)).trans h2) (by rw [i9, iP 3 (by norm_num) (by decide), h3])
  refine ⟨u1 + 1, by have := hu1; omega, ?_⟩
  rw [run_add, ← hs1]
  refine ⟨b1, b2, by rw [b7, a3]; ring, fun y hy hn => by rw [b3]; exact iP y hy hn,
    fun y hy h12 => by rw [b4]; exact iR y hy h12, fun i hi v hv w hw l hl => by
      rw [b5]; have := iD i hi v hv w hw l hl; push_cast at this ⊢; exact this,
    fun z hz1 hz2 => by rw [b5]; exact iM z hz1 (by simpa using hz2), fun z hz => by rw [b6]; exact iIM z hz,
    fun y hy1 hy2 => by rw [b5]; exact iN y hy1 hy2, fun c hc1 hc2 hn => by rw [b5]; exact iQ c hc1 hc2 hn,
    by rw [b6]; exact iL, by rw [b6]; exact iLd, fun q hq => by rw [b3]; exact iBP q hq,
    fun z hz => by rw [b6]; exact iBI z hz⟩

end DetANN.Thm11

theorem solution : type_of% @DetANN.Thm11.outer_pre_phase_c := @DetANN.Thm11.outer_pre_phase_c
