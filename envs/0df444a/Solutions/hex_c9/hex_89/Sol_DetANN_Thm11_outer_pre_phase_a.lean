-- Prove2me | solution 1 for DetANN.Thm11.outer_pre_phase_a
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T10:09:14.45575+00:00
-- url     : https://prove2.me/submissions/165b6600-a818-49e7-abfa-9428e6bb1aa2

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
import Theorems.hex_18.hex_bd.Thm_DetANN_Thm11_outer_pre_tables

namespace DetANN.HPIM.QP
end DetANN.HPIM.QP
namespace DetANN.HPIM
end DetANN.HPIM
namespace DetANN.HPIM.PP
end DetANN.HPIM.PP
namespace DetANN.Supplement.Thm32
end DetANN.Supplement.Thm32
namespace DetANN.HPIM.SegStep
end DetANN.HPIM.SegStep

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

-- ===== T11_Emb =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN.Supplement.Thm32 DetANN.HPIM.SegStep

lemma emb_of_eq {Q B : Program} (h : Q = B) : Embeds Q B 0 := fun i x hx => by subst h; simpa using hx

lemma emb_trans {Q M B : Program} {o : ℕ} (h1 : Embeds Q M 0) (h2 : Embeds M B o) : Embeds Q B o :=
  fun i x hx => by simpa using h1 (o + i) x (h2 i x hx)

lemma len_opre0 (c0 Cb K Cp X3 : ℕ) : (opre0 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre1 (c0 Cb K Cp X3 : ℕ) : (opre1 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre2 (c0 Cb K Cp X3 : ℕ) : (opre2 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre3 (c0 Cb K Cp X3 : ℕ) : (opre3 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre4 (c0 Cb K Cp X3 : ℕ) : (opre4 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre5 (c0 Cb K Cp X3 : ℕ) : (opre5 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre6 (c0 Cb K Cp X3 : ℕ) : (opre6 c0 Cb K Cp X3).length = 60 := rfl

lemma len_opre7 (c0 Cb K Cp X3 : ℕ) : (opre7 c0 Cb K Cp X3).length = 60 := rfl

lemma emb_opre6 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre6 c0 Cb K Cp X3) 360 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h)))))))))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre2, len_opre3, len_opre4, len_opre5, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_opre7 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre7 c0 Cb K Cp X3) 420 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h))))))))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre2, len_opre3, len_opre4, len_opre5, len_opre6, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_opre8 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre8 c0 Cb K Cp X3) 480 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h)))))))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre2, len_opre3, len_opre4, len_opre5, len_opre6, len_opre7, Nat.zero_add, Nat.reduceAdd] using h2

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

-- ===== T11_RelocF =====
open PNormReg PNormRegLib SmaleNinth DetANN

namespace T11RelocFAux

lemma run_succ (P : Program) (s : State) (ω : ℕ → Bool) (t : ℕ) :
    run P s ω (t + 1) = run P (step P ω s) ω t := by
  simp only [run, Function.iterate_succ_apply]

lemma run_add (P : Program) (s : State) (ω : ℕ → Bool) (t u : ℕ) :
    run P s ω (t + u) = run P (run P s ω u) ω t := by
  simp only [run, Function.iterate_add_apply]

lemma cellsWritten_zero (P : Program) (s : State) : cellsWritten P s 0 = ∅ := by
  simp [cellsWritten]

end T11RelocFAux

-- ===== T11_PreSegA =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

lemma ee_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 408) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 3) :
    (run Q s detTape 4).core.pc = 408 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 4).core.ptrs 41 = s.core.ptrs 41 + s.core.ptrs 4 ∧
      (∀ x, x ≠ 9 → x ≠ 41 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 48) hS360 rfl rfl rfl, cw_exec_at (i := 48) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 49) hS360 rfl rfl rfl, cw_exec_at (i := 49) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 50) hS360 rfl rfl rfl, cw_exec_at (i := 50) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 51) hS360 rfl rfl rfl, cw_exec_at (i := 51) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- `E = 1 + n d ≥ top`; `Y_T`, the reals of `B_T`. -/
lemma ee_exit_top (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 408) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 3 ≤ s.core.ptrs 9)
    (hb1 : s.core.ptrs 14 ≤ s.core.ptrs 41) :
    (run Q s detTape 17).core.pc = 429 ∧
      (run Q s detTape 17).halted = false ∧
      (run Q s detTape 17).core.ptrs 9 = 0 ∧
      (run Q s detTape 17).core.ptrs 12 = 2 ∧
      (run Q s detTape 17).core.ptrs 41 = s.core.ptrs 41 + 1 ∧
      (run Q s detTape 17).core.ptrs 42 = s.core.ptrs 3 + s.core.ptrs 5 + 3 ∧
      (run Q s detTape 17).core.ptrs 43 = 13 ∧
      (∀ x, x ≠ 9 → x ≠ 12 → x ≠ 41 → x ≠ 42 → x ≠ 43 → (run Q s detTape 17).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 17).core.regs 3 = (2 : ℝ) ∧
      (run Q s detTape 17).core.regs 9 = (((s.core.ptrs 3 : ℤ)) : ℝ) ∧
      (run Q s detTape 17).core.regs 10 = (((s.core.ptrs 5 : ℤ)) : ℝ) ∧
      (run Q s detTape 17).core.regs 11 = (((s.core.ptrs 6 : ℤ)) : ℝ) ∧
      (run Q s detTape 17).core.regs 12 = ((((2 : ℝ) * (((s.core.ptrs 3 : ℤ)) : ℝ)) * (((s.core.ptrs 5 : ℤ)) : ℝ)) / s.core.regs 2) ∧
      (run Q s detTape 17).core.regs 13 = (1 : ℝ) ∧
      (∀ x, x ≠ 3 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → (run Q s detTape 17).core.regs x = s.core.regs x) ∧
      (run Q s detTape 17).core.mem = s.core.mem ∧
      (run Q s detTape 17).integerMemory = s.integerMemory ∧
      (run Q s detTape 17).work = s.work + 17 ∧
      cellsWritten Q s 17 = ∅ := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  have hS420 := emb_trans hE (emb_opre7 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 hb1 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 48) hS360 rfl rfl rfl, cw_exec_at (i := 48) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 52) hS360 rfl rfl rfl, cw_exec_at (i := 52) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 54) hS360 rfl rfl rfl, cw_exec_at (i := 54) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 55) hS360 rfl rfl rfl, cw_exec_at (i := 55) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 56) hS360 rfl rfl rfl, cw_exec_at (i := 56) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 57) hS360 rfl rfl rfl, cw_exec_at (i := 57) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 58) hS360 rfl rfl rfl, cw_exec_at (i := 58) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 59) hS360 rfl rfl rfl, cw_exec_at (i := 59) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 0) hS420 rfl rfl rfl, cw_exec_at (i := 0) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 1) hS420 rfl rfl rfl, cw_exec_at (i := 1) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 2) hS420 rfl rfl rfl, cw_exec_at (i := 2) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 3) hS420 rfl rfl rfl, cw_exec_at (i := 3) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 4) hS420 rfl rfl rfl, cw_exec_at (i := 4) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 5) hS420 rfl rfl rfl, cw_exec_at (i := 5) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 6) hS420 rfl rfl rfl, cw_exec_at (i := 6) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 7) hS420 rfl rfl rfl, cw_exec_at (i := 7) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS420 rfl rfl rfl, cw_exec_at (i := 8) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

/-- `top > 1 + n d`: `E := top`. -/
lemma ee_exit_E (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 408) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 3 ≤ s.core.ptrs 9)
    (hb1 : s.core.ptrs 41 < s.core.ptrs 14) :
    (run Q s detTape 18).core.pc = 429 ∧
      (run Q s detTape 18).halted = false ∧
      (run Q s detTape 18).core.ptrs 9 = 0 ∧
      (run Q s detTape 18).core.ptrs 12 = 2 ∧
      (run Q s detTape 18).core.ptrs 41 = s.core.ptrs 14 + 1 ∧
      (run Q s detTape 18).core.ptrs 42 = s.core.ptrs 3 + s.core.ptrs 5 + 3 ∧
      (run Q s detTape 18).core.ptrs 43 = 13 ∧
      (∀ x, x ≠ 9 → x ≠ 12 → x ≠ 41 → x ≠ 42 → x ≠ 43 → (run Q s detTape 18).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 18).core.regs 3 = (2 : ℝ) ∧
      (run Q s detTape 18).core.regs 9 = (((s.core.ptrs 3 : ℤ)) : ℝ) ∧
      (run Q s detTape 18).core.regs 10 = (((s.core.ptrs 5 : ℤ)) : ℝ) ∧
      (run Q s detTape 18).core.regs 11 = (((s.core.ptrs 6 : ℤ)) : ℝ) ∧
      (run Q s detTape 18).core.regs 12 = ((((2 : ℝ) * (((s.core.ptrs 3 : ℤ)) : ℝ)) * (((s.core.ptrs 5 : ℤ)) : ℝ)) / s.core.regs 2) ∧
      (run Q s detTape 18).core.regs 13 = (1 : ℝ) ∧
      (∀ x, x ≠ 3 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → (run Q s detTape 18).core.regs x = s.core.regs x) ∧
      (run Q s detTape 18).core.mem = s.core.mem ∧
      (run Q s detTape 18).integerMemory = s.integerMemory ∧
      (run Q s detTape 18).work = s.work + 18 ∧
      cellsWritten Q s 18 = ∅ := by
  have hS360 := emb_trans hE (emb_opre6 c0 Cb K Cp X3)
  have hS420 := emb_trans hE (emb_opre7 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 hb1 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 48) hS360 rfl rfl rfl, cw_exec_at (i := 48) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 52) hS360 rfl rfl rfl, cw_exec_at (i := 52) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 53) hS360 rfl rfl rfl, cw_exec_at (i := 53) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 54) hS360 rfl rfl rfl, cw_exec_at (i := 54) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 55) hS360 rfl rfl rfl, cw_exec_at (i := 55) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 56) hS360 rfl rfl rfl, cw_exec_at (i := 56) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 57) hS360 rfl rfl rfl, cw_exec_at (i := 57) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 58) hS360 rfl rfl rfl, cw_exec_at (i := 58) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 59) hS360 rfl rfl rfl, cw_exec_at (i := 59) hS360 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 0) hS420 rfl rfl rfl, cw_exec_at (i := 0) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 1) hS420 rfl rfl rfl, cw_exec_at (i := 1) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 2) hS420 rfl rfl rfl, cw_exec_at (i := 2) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 3) hS420 rfl rfl rfl, cw_exec_at (i := 3) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 4) hS420 rfl rfl rfl, cw_exec_at (i := 4) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 5) hS420 rfl rfl rfl, cw_exec_at (i := 5) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 6) hS420 rfl rfl rfl, cw_exec_at (i := 6) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 7) hS420 rfl rfl rfl, cw_exec_at (i := 7) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS420 rfl rfl rfl, cw_exec_at (i := 8) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma btp_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 429) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 43) :
    (run Q s detTape 4).core.pc = 429 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (∀ x, x ≠ 9 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs 13 = (s.core.regs 13 * s.core.regs 12) ∧
      (∀ x, x ≠ 13 → (run Q s detTape 4).core.regs x = s.core.regs x) ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS420 := emb_trans hE (emb_opre7 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 9) hS420 rfl rfl rfl, cw_exec_at (i := 9) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 10) hS420 rfl rfl rfl, cw_exec_at (i := 10) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 11) hS420 rfl rfl rfl, cw_exec_at (i := 11) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 12) hS420 rfl rfl rfl, cw_exec_at (i := 12) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

/-- `B_T`. -/
lemma btp_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 429) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 43 ≤ s.core.ptrs 9) :
    (run Q s detTape 17).core.pc = 449 ∧
      (run Q s detTape 17).halted = false ∧
      (run Q s detTape 17).core.ptrs 12 = s.core.ptrs 3 + 2 ∧
      (run Q s detTape 17).core.ptrs 44 = 1 ∧
      (∀ x, x ≠ 12 → x ≠ 44 → (run Q s detTape 17).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 17).core.regs 3 = (1 : ℝ) ∧
      (run Q s detTape 17).core.regs 14 = ((((35123696 * (2 * (1 + 6 * c0)) ^ 13 : ℕ) : ℝ) * s.core.regs 13) + ((((((((s.core.ptrs 3 + 2 : ℤ)) : ℝ) * ((82 * (1 + 6 * c0) : ℕ) : ℝ)) * s.core.regs 9) * s.core.regs 10) * (s.core.regs 11 + (1 : ℝ))) / (s.core.regs 2 * s.core.regs 2))) ∧
      (run Q s detTape 17).core.regs 15 = ((((((((s.core.ptrs 3 + 2 : ℤ)) : ℝ) * ((82 * (1 + 6 * c0) : ℕ) : ℝ)) * s.core.regs 9) * s.core.regs 10) * (s.core.regs 11 + (1 : ℝ))) / (s.core.regs 2 * s.core.regs 2)) ∧
      (run Q s detTape 17).core.regs 16 = (s.core.regs 2 * s.core.regs 2) ∧
      (∀ x, x ≠ 3 → x ≠ 14 → x ≠ 15 → x ≠ 16 → (run Q s detTape 17).core.regs x = s.core.regs x) ∧
      (run Q s detTape 17).core.mem = s.core.mem ∧
      (run Q s detTape 17).integerMemory = s.integerMemory ∧
      (run Q s detTape 17).work = s.work + 17 ∧
      cellsWritten Q s 17 = ∅ := by
  have hS420 := emb_trans hE (emb_opre7 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 9) hS420 rfl rfl rfl, cw_exec_at (i := 9) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 13) hS420 rfl rfl rfl, cw_exec_at (i := 13) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 14) hS420 rfl rfl rfl, cw_exec_at (i := 14) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 15) hS420 rfl rfl rfl, cw_exec_at (i := 15) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 16) hS420 rfl rfl rfl, cw_exec_at (i := 16) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 17) hS420 rfl rfl rfl, cw_exec_at (i := 17) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 18) hS420 rfl rfl rfl, cw_exec_at (i := 18) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 19) hS420 rfl rfl rfl, cw_exec_at (i := 19) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS420 rfl rfl rfl, cw_exec_at (i := 20) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 21) hS420 rfl rfl rfl, cw_exec_at (i := 21) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 22) hS420 rfl rfl rfl, cw_exec_at (i := 22) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 23) hS420 rfl rfl rfl, cw_exec_at (i := 23) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 24) hS420 rfl rfl rfl, cw_exec_at (i := 24) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 25) hS420 rfl rfl rfl, cw_exec_at (i := 25) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 26) hS420 rfl rfl rfl, cw_exec_at (i := 26) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 27) hS420 rfl rfl rfl, cw_exec_at (i := 27) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 28) hS420 rfl rfl rfl, cw_exec_at (i := 28) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma tb0_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 449) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : ¬ (s.core.regs 14 - (((s.core.ptrs 44 : ℤ)) : ℝ)) ≤ 0) :
    (run Q s detTape 5).core.pc = 449 ∧
      (run Q s detTape 5).halted = false ∧
      (run Q s detTape 5).core.ptrs 44 = 2 * s.core.ptrs 44 ∧
      (∀ x, x ≠ 44 → (run Q s detTape 5).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 5).core.regs 8 = (s.core.regs 14 - (((s.core.ptrs 44 : ℤ)) : ℝ)) ∧
      (run Q s detTape 5).core.regs 12 = (((s.core.ptrs 44 : ℤ)) : ℝ) ∧
      (∀ x, x ≠ 8 → x ≠ 12 → (run Q s detTape 5).core.regs x = s.core.regs x) ∧
      (run Q s detTape 5).core.mem = s.core.mem ∧
      (run Q s detTape 5).integerMemory = s.integerMemory ∧
      (run Q s detTape 5).work = s.work + 5 ∧
      cellsWritten Q s 5 = ∅ := by
  have hS420 := emb_trans hE (emb_opre7 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 29) hS420 rfl rfl rfl, cw_exec_at (i := 29) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 30) hS420 rfl rfl rfl, cw_exec_at (i := 30) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 31) hS420 rfl rfl rfl, cw_exec_at (i := 31) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 32) hS420 rfl rfl rfl, cw_exec_at (i := 32) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 33) hS420 rfl rfl rfl, cw_exec_at (i := 33) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma tb0_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 449) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : (s.core.regs 14 - (((s.core.ptrs 44 : ℤ)) : ℝ)) ≤ 0) :
    (run Q s detTape 5).core.pc = 456 ∧
      (run Q s detTape 5).halted = false ∧
      (run Q s detTape 5).core.ptrs 9 = 0 ∧
      (run Q s detTape 5).core.ptrs 45 = s.core.ptrs 42 ∧
      (∀ x, x ≠ 9 → x ≠ 45 → (run Q s detTape 5).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 5).core.regs 8 = (s.core.regs 14 - (((s.core.ptrs 44 : ℤ)) : ℝ)) ∧
      (run Q s detTape 5).core.regs 12 = (((s.core.ptrs 44 : ℤ)) : ℝ) ∧
      (∀ x, x ≠ 8 → x ≠ 12 → (run Q s detTape 5).core.regs x = s.core.regs x) ∧
      (run Q s detTape 5).core.mem = s.core.mem ∧
      (run Q s detTape 5).integerMemory = s.integerMemory ∧
      (run Q s detTape 5).work = s.work + 5 ∧
      cellsWritten Q s 5 = ∅ := by
  have hS420 := emb_trans hE (emb_opre7 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 29) hS420 rfl rfl rfl, cw_exec_at (i := 29) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 30) hS420 rfl rfl rfl, cw_exec_at (i := 30) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 31) hS420 rfl rfl rfl, cw_exec_at (i := 31) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 34) hS420 rfl rfl rfl, cw_exec_at (i := 34) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 35) hS420 rfl rfl rfl, cw_exec_at (i := 35) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, (by simp)⟩

lemma rd0_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 456) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 44) :
    (run Q s detTape 4).core.pc = 456 ∧
      (run Q s detTape 4).halted = false ∧
      (run Q s detTape 4).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 4).core.ptrs 45 = 2 * s.core.ptrs 45 ∧
      (∀ x, x ≠ 9 → x ≠ 45 → (run Q s detTape 4).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 4).core.regs = s.core.regs ∧
      (run Q s detTape 4).core.mem = s.core.mem ∧
      (run Q s detTape 4).integerMemory = s.integerMemory ∧
      (run Q s detTape 4).work = s.work + 4 ∧
      cellsWritten Q s 4 = ∅ := by
  have hS420 := emb_trans hE (emb_opre7 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 36) hS420 rfl rfl rfl, cw_exec_at (i := 36) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 37) hS420 rfl rfl rfl, cw_exec_at (i := 37) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 38) hS420 rfl rfl rfl, cw_exec_at (i := 38) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 39) hS420 rfl rfl rfl, cw_exec_at (i := 39) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- `b_T = E + R_T`; the header of `W_T`. -/
lemma rd0_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 456) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 44 ≤ s.core.ptrs 9) :
    (run Q s detTape 9).core.pc = 468 ∧
      (run Q s detTape 9).halted = false ∧
      (run Q s detTape 9).core.ptrs 9 = 0 ∧
      (run Q s detTape 9).core.ptrs 20 = s.core.ptrs 41 + s.core.ptrs 45 + 1 ∧
      (run Q s detTape 9).core.ptrs 46 = s.core.ptrs 41 + s.core.ptrs 45 ∧
      (run Q s detTape 9).core.ptrs 47 = 1 ∧
      (∀ x, x ≠ 9 → x ≠ 20 → x ≠ 46 → x ≠ 47 → (run Q s detTape 9).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 9).core.regs = s.core.regs ∧
      (run Q s detTape 9).core.mem (s.core.ptrs 41 + s.core.ptrs 45) = s.core.regs 2 ∧
      (∀ z, z ≠ s.core.ptrs 41 + s.core.ptrs 45 → (run Q s detTape 9).core.mem z = s.core.mem z) ∧
      (run Q s detTape 9).integerMemory (s.core.ptrs 41 + s.core.ptrs 45) = s.core.ptrs 3 ∧
      (run Q s detTape 9).integerMemory (s.core.ptrs 41 + s.core.ptrs 45 + 1) = s.core.ptrs 5 ∧
      (∀ z, z ≠ s.core.ptrs 41 + s.core.ptrs 45 → z ≠ s.core.ptrs 41 + s.core.ptrs 45 + 1 → (run Q s detTape 9).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 9).work = s.work + 9 ∧
      ∀ c ∈ cellsWritten Q s 9, c = (true, s.core.ptrs 41 + s.core.ptrs 45) ∨ c = (false, s.core.ptrs 41 + s.core.ptrs 45) ∨ c = (false, s.core.ptrs 41 + s.core.ptrs 45 + 1) := by
  have hS420 := emb_trans hE (emb_opre7 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 36) hS420 rfl rfl rfl, cw_exec_at (i := 36) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 40) hS420 rfl rfl rfl, cw_exec_at (i := 40) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 41) hS420 rfl rfl rfl, cw_exec_at (i := 41) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 42) hS420 rfl rfl rfl, cw_exec_at (i := 42) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 43) hS420 rfl rfl rfl, cw_exec_at (i := 43) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 44) hS420 rfl rfl rfl, cw_exec_at (i := 44) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 45) hS420 rfl rfl rfl, cw_exec_at (i := 45) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 46) hS420 rfl rfl rfl, cw_exec_at (i := 46) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS420 rfl rfl rfl, cw_exec_at (i := 47) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; rcases hc with h | h | h <;> subst h <;> simp <;> omega)⟩

/-- Enter the relocated `pre`. -/
lemma ti_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 468) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 3 ≤ s.core.ptrs 9) :
    (run Q s detTape 1).core.pc = 485 ∧
      (run Q s detTape 1).halted = false ∧
      (run Q s detTape 1).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 1).core.regs = s.core.regs ∧
      (run Q s detTape 1).core.mem = s.core.mem ∧
      (run Q s detTape 1).integerMemory = s.integerMemory ∧
      (run Q s detTape 1).work = s.work + 1 ∧
      cellsWritten Q s 1 = ∅ := by
  have hS420 := emb_trans hE (emb_opre7 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 48) hS420 rfl rfl rfl, cw_exec_at (i := 48) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by simp)⟩

lemma ti_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (rv : ℤ) (s : State)
    (hpc : s.core.pc = 468) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 15 + s.core.ptrs 9) = rv)
    (hb0 : s.core.ptrs 9 < s.core.ptrs 3) :
    (run Q s detTape 6).core.pc = 474 ∧
      (run Q s detTape 6).halted = false ∧
      (run Q s detTape 6).core.ptrs 20 = s.core.ptrs 15 + s.core.ptrs 9 ∧
      (run Q s detTape 6).core.ptrs 38 = 0 ∧
      (run Q s detTape 6).core.ptrs 48 = rv ∧
      (run Q s detTape 6).core.ptrs 49 = s.core.ptrs 46 + s.core.ptrs 47 + s.core.ptrs 9 ∧
      (∀ x, x ≠ 20 → x ≠ 38 → x ≠ 48 → x ≠ 49 → (run Q s detTape 6).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 6).core.regs = s.core.regs ∧
      (run Q s detTape 6).core.mem = s.core.mem ∧
      (run Q s detTape 6).integerMemory = s.integerMemory ∧
      (run Q s detTape 6).work = s.work + 6 ∧
      cellsWritten Q s 6 = ∅ := by
  have hS420 := emb_trans hE (emb_opre7 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 hb0 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 15 + ptrs 9 → im z = rv := fun z hz => hz ▸ fi0
  rw [hpc]
  rw [run_exec_at (i := 48) hS420 rfl rfl rfl, cw_exec_at (i := 48) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 49) hS420 rfl rfl rfl, cw_exec_at (i := 49) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 50) hS420 rfl rfl rfl, cw_exec_at (i := 50) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0]
  rw [run_exec_at (i := 51) hS420 rfl rfl rfl, cw_exec_at (i := 51) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 52) hS420 rfl rfl rfl, cw_exec_at (i := 52) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 53) hS420 rfl rfl rfl, cw_exec_at (i := 53) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

/-- Copy one coordinate into `W_T`. -/
lemma tc_step (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (xv : ℝ) (s : State)
    (hpc : s.core.pc = 474) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fr0 : s.core.mem (s.core.ptrs 48 + s.core.ptrs 38) = xv)
    (hb0 : s.core.ptrs 38 < s.core.ptrs 4) :
    (run Q s detTape 7).core.pc = 474 ∧
      (run Q s detTape 7).halted = false ∧
      (run Q s detTape 7).core.ptrs 20 = s.core.ptrs 49 + s.core.ptrs 38 ∧
      (run Q s detTape 7).core.ptrs 38 = s.core.ptrs 38 + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 38 → (run Q s detTape 7).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 7).core.regs 12 = xv ∧
      (∀ x, x ≠ 12 → (run Q s detTape 7).core.regs x = s.core.regs x) ∧
      (run Q s detTape 7).core.mem (s.core.ptrs 49 + s.core.ptrs 38) = xv ∧
      (∀ z, z ≠ s.core.ptrs 49 + s.core.ptrs 38 → (run Q s detTape 7).core.mem z = s.core.mem z) ∧
      (run Q s detTape 7).integerMemory = s.integerMemory ∧
      (run Q s detTape 7).work = s.work + 7 ∧
      ∀ c ∈ cellsWritten Q s 7, c = (true, s.core.ptrs 49 + s.core.ptrs 38) := by
  have hS420 := emb_trans hE (emb_opre7 c0 Cb K Cp X3)
  have hS480 := emb_trans hE (emb_opre8 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fr0 hb0 ⊢
  subst hh
  have er0 : ∀ z, z = ptrs 48 + ptrs 38 → mem z = xv := fun z hz => hz ▸ fr0
  rw [hpc]
  rw [run_exec_at (i := 54) hS420 rfl rfl rfl, cw_exec_at (i := 54) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 55) hS420 rfl rfl rfl, cw_exec_at (i := 55) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 56) hS420 rfl rfl rfl, cw_exec_at (i := 56) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [er0]
  rw [run_exec_at (i := 57) hS420 rfl rfl rfl, cw_exec_at (i := 57) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 58) hS420 rfl rfl rfl, cw_exec_at (i := 58) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 59) hS420 rfl rfl rfl, cw_exec_at (i := 59) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 0) hS480 rfl rfl rfl, cw_exec_at (i := 0) hS480 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

lemma tc_exit (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 474) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 4 ≤ s.core.ptrs 38) :
    (run Q s detTape 5).core.pc = 468 ∧
      (run Q s detTape 5).halted = false ∧
      (run Q s detTape 5).core.ptrs 9 = s.core.ptrs 9 + 1 ∧
      (run Q s detTape 5).core.ptrs 47 = s.core.ptrs 47 + s.core.ptrs 5 - 1 ∧
      (∀ x, x ≠ 9 → x ≠ 47 → (run Q s detTape 5).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 5).core.regs = s.core.regs ∧
      (run Q s detTape 5).core.mem = s.core.mem ∧
      (run Q s detTape 5).integerMemory = s.integerMemory ∧
      (run Q s detTape 5).work = s.work + 5 ∧
      cellsWritten Q s 5 = ∅ := by
  have hS420 := emb_trans hE (emb_opre7 c0 Cb K Cp X3)
  have hS480 := emb_trans hE (emb_opre8 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 54) hS420 rfl rfl rfl, cw_exec_at (i := 54) hS420 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 1) hS480 rfl rfl rfl, cw_exec_at (i := 1) hS480 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 2) hS480 rfl rfl rfl, cw_exec_at (i := 2) hS480 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 3) hS480 rfl rfl rfl, cw_exec_at (i := 3) hS480 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 4) hS480 rfl rfl rfl, cw_exec_at (i := 4) hS480 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, rfl, rfl, (by simp)⟩

end DetANN.Thm11

-- ===== T11_PreA5 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

lemma BT_le (c0 n dp kk : ℕ) (τ : ℝ) : BT c0 n dp kk τ ≤ (2 ^ JT c0 n dp kk τ : ℕ) := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) ⌈BT c0 n dp kk τ⌉₊
  exact (Nat.le_ceil _).trans (by exact_mod_cast h)

lemma lt_BT (c0 n dp kk : ℕ) (τ : ℝ) (j : ℕ) (hj : j < JT c0 n dp kk τ) : ((2 ^ j : ℕ) : ℝ) < BT c0 n dp kk τ := by
  have h := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).1 hj
  exact Nat.lt_ceil.1 h

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

lemma ee_loop (n d : ℕ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h3 : s₀.core.ptrs 3 = n) (h4 : s₀.core.ptrs 4 = d) :
    ∀ (m i : ℕ) (s : State), i + m = n → s.core.ptrs 9 = (i : ℤ) → s.core.ptrs 41 = 1 + (i : ℤ) * d →
      F11 {9, 41} ∅ (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 408 → s.halted = false →
      ∃ u, u ≤ m * 4 ∧ (run Q s detTape u).core.pc = 408 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = (n : ℤ) ∧ (run Q s detTape u).core.ptrs 41 = 1 + (n : ℤ) * d ∧
          F11 {9, 41} ∅ (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m i s hm i9 i41 iF hpc hh
  refine loop11 (Q := Q) (H := 408) (fun (i : ℕ) (s : State) => s.core.ptrs 9 = (i : ℤ) ∧
      s.core.ptrs 41 = 1 + (i : ℤ) * d ∧ F11 {9, 41} ∅ (fun _ => False) (fun _ => False) s₀ s) n 4 ?_
      m i s hm ⟨i9, i41, iF⟩ hpc hh
  intro i s hi ⟨i9, i41, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, _⟩ := ee_step Q c0 Cb K Cp X3 hE s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [i9, (iF.1 3 (by decide)).trans h3]; exact_mod_cast hi)
  refine ⟨4, le_rfl, g1, g2, g9, by rw [g3, i9]; push_cast; ring,
    by rw [g4, i41, (iF.1 4 (by decide)).trans h4]; push_cast; ring, ?_⟩
  exact f11_trans iF ⟨fun y hy => g5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
    fun y _ => by rw [g6], fun z _ => by rw [g7], fun z _ => by rw [g8]⟩

lemma btp_loop (x : ℝ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h43 : s₀.core.ptrs 43 = 13) (h12 : s₀.core.regs 12 = x) :
    ∀ (m i : ℕ) (s : State), i + m = 13 → s.core.ptrs 9 = (i : ℤ) → s.core.regs 13 = x ^ i →
      F11 {9} {13} (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 429 → s.halted = false →
      ∃ u, u ≤ m * 4 ∧ (run Q s detTape u).core.pc = 429 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = ((13 : ℕ) : ℤ) ∧ (run Q s detTape u).core.regs 13 = x ^ 13 ∧
          F11 {9} {13} (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m i s hm i9 i13 iF hpc hh
  refine loop11 (Q := Q) (H := 429) (fun (i : ℕ) (s : State) => s.core.ptrs 9 = (i : ℤ) ∧
      s.core.regs 13 = x ^ i ∧ F11 {9} {13} (fun _ => False) (fun _ => False) s₀ s) 13 4 ?_
      m i s hm ⟨i9, i13, iF⟩ hpc hh
  intro i s hi ⟨i9, i13, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, _⟩ := btp_step Q c0 Cb K Cp X3 hE s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [i9, (iF.1 43 (by decide)).trans h43]; exact_mod_cast hi)
  refine ⟨4, le_rfl, g1, g2, g9, by rw [g3, i9]; push_cast; ring,
    by rw [g5, i13, (iF.2.1 12 (by decide)).trans h12]; ring, ?_⟩
  exact f11_trans iF ⟨fun y hy => g4 y (by rintro rfl; simp at hy), fun y hy => g6 y (by rintro rfl; simp at hy),
    fun z _ => by rw [g7], fun z _ => by rw [g8]⟩

lemma tb_loop (B : ℝ) (J : ℕ) (hJ : ∀ j < J, ((2 ^ j : ℕ) : ℝ) < B) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h14 : s₀.core.regs 14 = B) :
    ∀ (m j : ℕ) (s : State), j + m = J → s.core.ptrs 44 = ((2 ^ j : ℕ) : ℤ) →
      F11 {44} {8, 12} (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 449 → s.halted = false →
      ∃ u, u ≤ m * 5 ∧ (run Q s detTape u).core.pc = 449 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 44 = ((2 ^ J : ℕ) : ℤ) ∧
          F11 {44} {8, 12} (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m j s hm i44 iF hpc hh
  refine loop11 (Q := Q) (H := 449) (fun (j : ℕ) (s : State) => s.core.ptrs 44 = ((2 ^ j : ℕ) : ℤ) ∧
      F11 {44} {8, 12} (fun _ => False) (fun _ => False) s₀ s) J 5 ?_ m j s hm ⟨i44, iF⟩ hpc hh
  intro j s hj ⟨i44, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, -, -, g7, g8, g9, g10, _⟩ := tb0_step Q c0 Cb K Cp X3 hE s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [i44, (iF.2.1 14 (by decide)).trans h14]; have := hJ j hj; push_cast at this ⊢; linarith)
  refine ⟨5, le_rfl, g1, g2, g10, by rw [g3, i44]; push_cast; ring, ?_⟩
  exact f11_trans iF ⟨fun y hy => g4 y (by rintro rfl; simp at hy), fun y hy => g7 y (by rintro rfl; simp at hy)
    (by rintro rfl; simp at hy), fun z _ => by rw [g8], fun z _ => by rw [g9]⟩

lemma rd_loop (Y : ℤ) (T : ℕ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0) (h1 : s₀.core.ptrs 1 = 1)
    (h2 : s₀.core.ptrs 2 = 2) (h44 : s₀.core.ptrs 44 = T) :
    ∀ (m i : ℕ) (s : State), i + m = T → s.core.ptrs 9 = (i : ℤ) → s.core.ptrs 45 = Y * 2 ^ i →
      F11 {9, 45} ∅ (fun _ => False) (fun _ => False) s₀ s → s.core.pc = 456 → s.halted = false →
      ∃ u, u ≤ m * 4 ∧ (run Q s detTape u).core.pc = 456 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 9 = (T : ℤ) ∧ (run Q s detTape u).core.ptrs 45 = Y * 2 ^ T ∧
          F11 {9, 45} ∅ (fun _ => False) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m i s hm i9 i45 iF hpc hh
  refine loop11 (Q := Q) (H := 456) (fun (i : ℕ) (s : State) => s.core.ptrs 9 = (i : ℤ) ∧
      s.core.ptrs 45 = Y * 2 ^ i ∧ F11 {9, 45} ∅ (fun _ => False) (fun _ => False) s₀ s) T 4 ?_
      m i s hm ⟨i9, i45, iF⟩ hpc hh
  intro i s hi ⟨i9, i45, iF⟩ hpc hh
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, _⟩ := rd0_step Q c0 Cb K Cp X3 hE s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [i9, (iF.1 44 (by decide)).trans h44]; exact_mod_cast hi)
  refine ⟨4, le_rfl, g1, g2, g9, by rw [g3, i9]; push_cast; ring, by rw [g4, i45]; ring, ?_⟩
  exact f11_trans iF ⟨fun y hy => g5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
    fun y _ => by rw [g6], fun z _ => by rw [g7], fun z _ => by rw [g8]⟩

/-- The A5 head: `E`, `Y_T`, `B_T` and the least power of two `T̄ ≥ B_T`, up to the radius doubling. -/
lemma phaseA5a (n d dp kk : ℕ) (top : ℤ) (τ : ℝ) (s : State) (hpc : s.core.pc = 408) (hh : s.halted = false)
    (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2) (h3 : s.core.ptrs 3 = n)
    (h4 : s.core.ptrs 4 = d) (h5 : s.core.ptrs 5 = dp) (h6 : s.core.ptrs 6 = kk) (h9 : s.core.ptrs 9 = 0)
    (h14 : s.core.ptrs 14 = top) (h41 : s.core.ptrs 41 = 1) (r2 : s.core.regs 2 = τ) :
    ∃ u, u ≤ 4 * n + 92 + 5 * JT c0 n dp kk τ ∧ (run Q s detTape u).core.pc = 456 ∧
      (run Q s detTape u).halted = false ∧ (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 9 = 0 ∧ (run Q s detTape u).core.ptrs 41 = max top (1 + n * d) + 1 ∧
      (run Q s detTape u).core.ptrs 42 = n + dp + 3 ∧
      (run Q s detTape u).core.ptrs 44 = ((2 ^ JT c0 n dp kk τ : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 45 = n + dp + 3 ∧
      F11 {9, 12, 41, 42, 43, 44, 45} {3, 8, 9, 10, 11, 12, 13, 14, 15, 16} (fun _ => False) (fun _ => False)
        s (run Q s detTape u) := by
  obtain ⟨u1, hu1, a1, a2, a3, a4, a5, aF⟩ := ee_loop Q c0 Cb K Cp X3 hE n d s h0 h1 h2 h3 h4 n 0 s (by omega)
    (by rw [h9]; simp) (by rw [h41]; simp) (f11_refl _ _ _ _ _) hpc hh
  set s1 := run Q s detTape u1 with hs1
  have p1 : ∀ y, y ≠ 9 → y ≠ 41 → s1.core.ptrs y = s.core.ptrs y := fun y a b => aF.1 y (by simp [a, b])
  -- the two exits of the `E` loop have the same shape
  have hx : ∃ u2, (u2 = 17 ∨ u2 = 18) ∧ (run Q s1 detTape u2).core.pc = 429 ∧
      (run Q s1 detTape u2).halted = false ∧ (run Q s1 detTape u2).core.ptrs 9 = 0 ∧
      (run Q s1 detTape u2).core.ptrs 12 = 2 ∧ (run Q s1 detTape u2).core.ptrs 41 = max top (1 + n * d) + 1 ∧
      (run Q s1 detTape u2).core.ptrs 42 = s1.core.ptrs 3 + s1.core.ptrs 5 + 3 ∧
      (run Q s1 detTape u2).core.ptrs 43 = 13 ∧
      (∀ x, x ≠ 9 → x ≠ 12 → x ≠ 41 → x ≠ 42 → x ≠ 43 → (run Q s1 detTape u2).core.ptrs x = s1.core.ptrs x) ∧
      (run Q s1 detTape u2).core.regs 3 = (2 : ℝ) ∧
      (run Q s1 detTape u2).core.regs 9 = (((s1.core.ptrs 3 : ℤ)) : ℝ) ∧
      (run Q s1 detTape u2).core.regs 10 = (((s1.core.ptrs 5 : ℤ)) : ℝ) ∧
      (run Q s1 detTape u2).core.regs 11 = (((s1.core.ptrs 6 : ℤ)) : ℝ) ∧
      (run Q s1 detTape u2).core.regs 12 =
        ((((2 : ℝ) * (((s1.core.ptrs 3 : ℤ)) : ℝ)) * (((s1.core.ptrs 5 : ℤ)) : ℝ)) / s1.core.regs 2) ∧
      (run Q s1 detTape u2).core.regs 13 = (1 : ℝ) ∧
      (∀ x, x ≠ 3 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 →
        (run Q s1 detTape u2).core.regs x = s1.core.regs x) ∧
      (run Q s1 detTape u2).core.mem = s1.core.mem ∧ (run Q s1 detTape u2).integerMemory = s1.integerMemory ∧
      (run Q s1 detTape u2).work = s1.work + u2 := by
    have q0 := (p1 0 (by decide) (by decide)).trans h0
    have q1 := (p1 1 (by decide) (by decide)).trans h1
    have q2 := (p1 2 (by decide) (by decide)).trans h2
    have q14 := (p1 14 (by decide) (by decide)).trans h14
    have hb0 : s1.core.ptrs 3 ≤ s1.core.ptrs 9 := by rw [a4, (p1 3 (by decide) (by decide)).trans h3]
    rcases le_or_gt top (1 + n * d) with ht | ht
    · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, _⟩ :=
        ee_exit_top Q c0 Cb K Cp X3 hE s1 a1 a2 q0 q1 q2 hb0 (by rw [q14, a5]; exact ht)
      exact ⟨17, Or.inl rfl, g1, g2, g3, g4, by rw [g5, a5, max_eq_right ht], g6, g7, g8, g9, g10, g11, g12, g13,
        g14, g15, g16, g17, g18⟩
    · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, _⟩ :=
        ee_exit_E Q c0 Cb K Cp X3 hE s1 a1 a2 q0 q1 q2 hb0 (by rw [q14, a5]; exact ht)
      exact ⟨18, Or.inr rfl, g1, g2, g3, g4, by rw [g5, q14, max_eq_left ht.le], g6, g7, g8, g9, g10, g11, g12, g13,
        g14, g15, g16, g17, g18⟩
  obtain ⟨u2, hu2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18⟩ := hx
  set s2 := run Q s1 detTape u2 with hs2
  have P2 : ∀ y, y ≠ 9 → y ≠ 12 → y ≠ 41 → y ≠ 42 → y ≠ 43 → s2.core.ptrs y = s.core.ptrs y :=
    fun y a b c d' e => by rw [b8 y a b c d' e, p1 y a c]
  have e3 : s1.core.ptrs 3 = n := (p1 3 (by decide) (by decide)).trans h3
  have e5 : s1.core.ptrs 5 = dp := (p1 5 (by decide) (by decide)).trans h5
  have e6 : s1.core.ptrs 6 = kk := (p1 6 (by decide) (by decide)).trans h6
  have er2 : s1.core.regs 2 = τ := (aF.2.1 2 (by simp)).trans r2
  obtain ⟨u3, hu3, c1, c2, c3, c4, c5, cF⟩ := btp_loop Q c0 Cb K Cp X3 hE _ s2
    ((P2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0)
    ((P2 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((P2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2) b7 b13 13 0 s2 (by omega)
    (by rw [b3]; simp) (by rw [b14]; simp) (f11_refl _ _ _ _ _) b1 b2
  set s3 := run Q s2 detTape u3 with hs3
  have P3 : ∀ y, y ≠ 9 → s3.core.ptrs y = s2.core.ptrs y := fun y a => cF.1 y (by simp [a])
  have R3 : ∀ y, y ≠ 13 → s3.core.regs y = s2.core.regs y := fun y a => cF.2.1 y (by simp [a])
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, _⟩ := btp_exit Q c0 Cb K Cp X3 hE s3 c1 c2
    ((P3 0 (by decide)).trans ((P2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0))
    ((P3 1 (by decide)).trans ((P2 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1))
    ((P3 2 (by decide)).trans ((P2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2))
    (by rw [c4, P3 43 (by decide), b7]; rfl)
  set s4 := run Q s3 detTape 17 with hs4
  have hB : s4.core.regs 14 = BT c0 n dp kk τ := by
    rw [d7, c5, R3 9 (by decide), R3 10 (by decide), R3 11 (by decide), R3 2 (by decide), b10, b11, b12,
      b15 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), er2, e3, e5, e6,
      P3 3 (by decide), P2 3 (by decide) (by decide) (by decide) (by decide) (by decide), h3]
    unfold BT; push_cast; ring
  obtain ⟨u5, hu5, f1, f2, f3, f4, fF⟩ := tb_loop Q c0 Cb K Cp X3 hE (BT c0 n dp kk τ) (JT c0 n dp kk τ)
    (lt_BT c0 n dp kk τ) s4
    ((d5 0 (by decide) (by decide)).trans ((P3 0 (by decide)).trans
      ((P2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0)))
    ((d5 1 (by decide) (by decide)).trans ((P3 1 (by decide)).trans
      ((P2 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)))
    ((d5 2 (by decide) (by decide)).trans ((P3 2 (by decide)).trans
      ((P2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2))) hB
    (JT c0 n dp kk τ) 0 s4 (by omega) (by rw [d4]; simp) (f11_refl _ _ _ _ _) d1 d2
  set s5 := run Q s4 detTape u5 with hs5
  have P5 : ∀ y, y ≠ 44 → s5.core.ptrs y = s4.core.ptrs y := fun y a => fF.1 y (by simp [a])
  have P4 : ∀ y, y ≠ 12 → y ≠ 44 → s4.core.ptrs y = s3.core.ptrs y := d5
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, _⟩ := tb0_exit Q c0 Cb K Cp X3 hE s5 f1 f2
    ((P5 0 (by decide)).trans (d5 0 (by decide) (by decide) |>.trans ((P3 0 (by decide)).trans
      ((P2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0))))
    ((P5 1 (by decide)).trans (d5 1 (by decide) (by decide) |>.trans ((P3 1 (by decide)).trans
      ((P2 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1))))
    ((P5 2 (by decide)).trans (d5 2 (by decide) (by decide) |>.trans ((P3 2 (by decide)).trans
      ((P2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2))))
    (by rw [f4, (fF.2.1 14 (by decide)).trans hB]; have := BT_le c0 n dp kk τ; push_cast at this ⊢; linarith)
  set s6 := run Q s5 detTape 5 with hs6
  have hrun : run Q s detTape (u1 + u2 + u3 + 17 + u5 + 5) = s6 := by simp only [run_add]; rfl
  refine ⟨u1 + u2 + u3 + 17 + u5 + 5, by omega, ?_⟩
  rw [hrun]
  have P6 : ∀ y, y ≠ 9 → y ≠ 45 → s6.core.ptrs y = s5.core.ptrs y := g5
  refine ⟨g1, g2, by rw [g11, f3, d13, c3, b18, a3]; ring, g3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [P6 41 (by decide) (by decide), P5 41 (by decide), P4 41 (by decide) (by decide), P3 41 (by decide), b5]
  · rw [P6 42 (by decide) (by decide), P5 42 (by decide), P4 42 (by decide) (by decide), P3 42 (by decide), b6,
      e3, e5]
  · rw [P6 44 (by decide) (by decide), f4]
  · rw [g4, P5 42 (by decide), P4 42 (by decide) (by decide), P3 42 (by decide), b6, e3, e5]
  · refine ⟨fun y hy => ?_, fun y hy => ?_, fun z _ => ?_, fun z _ => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      obtain ⟨y9, y12, y41, y42, y43, y44, y45⟩ := hy
      rw [P6 y y9 y45, P5 y y44, P4 y y12 y44, P3 y y9, P2 y y9 y12 y41 y42 y43]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      obtain ⟨y3, y8, y9, y10, y11, y12, y13, y14, y15, y16⟩ := hy
      rw [g8 y y8 y12, fF.2.1 y (by simp [y8, y12]), d10 y y3 y14 y15 y16, R3 y y13,
        b15 y y3 y9 y10 y11 y12 y13, aF.2.1 y (by simp)]
    · rw [g9, fF.2.2.1 z id, d11, cF.2.2.1 z id, b16, aF.2.2.1 z id]
    · rw [g10, fF.2.2.2 z id, d12, cF.2.2.2 z id, b17, aF.2.2.2 z id]

end DetANN.Thm11

-- ===== T11_PreA6 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

lemma phaseA5b (n dp T : ℕ) (Ev Y : ℤ) (τ : ℝ) (s : State) (hpc : s.core.pc = 456) (hh : s.halted = false)
    (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2) (h3 : s.core.ptrs 3 = n)
    (h5 : s.core.ptrs 5 = dp) (h9 : s.core.ptrs 9 = 0) (h41 : s.core.ptrs 41 = Ev)
    (h44 : s.core.ptrs 44 = T) (h45 : s.core.ptrs 45 = Y) (r2 : s.core.regs 2 = τ) :
    ∃ u, u ≤ 4 * T + 9 ∧ (run Q s detTape u).core.pc = 468 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 9 = 0 ∧
      (run Q s detTape u).core.ptrs 45 = Y * 2 ^ T ∧ (run Q s detTape u).core.ptrs 46 = Ev + Y * 2 ^ T ∧
      (run Q s detTape u).core.ptrs 47 = 1 ∧
      (run Q s detTape u).core.mem (Ev + Y * 2 ^ T) = τ ∧
      (run Q s detTape u).integerMemory (Ev + Y * 2 ^ T) = n ∧
      (run Q s detTape u).integerMemory (Ev + Y * 2 ^ T + 1) = dp ∧
      F11 {9, 20, 45, 46, 47} ∅ (fun z => z = Ev + Y * 2 ^ T)
        (fun z => z = Ev + Y * 2 ^ T ∨ z = Ev + Y * 2 ^ T + 1) s (run Q s detTape u) := by
  obtain ⟨u1, hu1, a1, a2, a3, a4, a5, aF⟩ := rd_loop Q c0 Cb K Cp X3 hE Y T s h0 h1 h2 h44 T 0 s (by omega)
    (by rw [h9]; simp) (by rw [h45]; simp) (f11_refl _ _ _ _ _) hpc hh
  set s1 := run Q s detTape u1 with hs1
  have p1 : ∀ y, y ≠ 9 → y ≠ 45 → s1.core.ptrs y = s.core.ptrs y := fun y a b => aF.1 y (by simp [a, b])
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, _⟩ := rd0_exit Q c0 Cb K Cp X3 hE s1 a1 a2
    ((p1 0 (by decide) (by decide)).trans h0) ((p1 1 (by decide) (by decide)).trans h1)
    ((p1 2 (by decide) (by decide)).trans h2) (by rw [a4, (p1 44 (by decide) (by decide)).trans h44])
  have e41 := (p1 41 (by decide) (by decide)).trans h41
  have hb : s1.core.ptrs 41 + s1.core.ptrs 45 = Ev + Y * 2 ^ T := by rw [e41, a5]
  refine ⟨u1 + 9, by omega, ?_⟩
  rw [run_add, ← hs1]
  refine ⟨b1, b2, by rw [b14, a3]; ring, b3, by rw [b7 45 (by decide) (by decide) (by decide) (by decide), a5],
    by rw [b5, hb], b6, by rw [← hb, b9, (aF.2.1 2 (by simp)).trans r2],
    by rw [← hb, b11, (p1 3 (by decide) (by decide)).trans h3],
    by rw [← hb, b12, (p1 5 (by decide) (by decide)).trans h5], ?_⟩
  refine ⟨fun y hy => ?_, fun y _ => by rw [b8, aF.2.1 y (by simp)], fun z hz => ?_, fun z hz => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [b7 y hy.1 hy.2.1 hy.2.2.2.1 hy.2.2.2.2, p1 y hy.1 hy.2.2.1]
  · rw [b10 z (by rw [hb]; exact hz), aF.2.2.1 z id]
  · rw [b13 z (by rw [hb]; exact fun h => hz (Or.inl h)) (by rw [hb]; exact fun h => hz (Or.inr h)),
      aF.2.2.2 z id]

/-- Copy one point: `mem (dst + c) := mem (src + c)`, `c < d`. -/
lemma tc_loop (d : ℕ) (src dst : ℤ) (x : ℕ → ℝ) (s₀ : State) (h0 : s₀.core.ptrs 0 = 0)
    (h1 : s₀.core.ptrs 1 = 1) (h2 : s₀.core.ptrs 2 = 2) (h4 : s₀.core.ptrs 4 = d) (h48 : s₀.core.ptrs 48 = src)
    (h49 : s₀.core.ptrs 49 = dst) (hx : ∀ c < d, s₀.core.mem (src + c) = x c)
    (hsep : src + d ≤ dst ∨ dst + d ≤ src) :
    ∀ (m c : ℕ) (s : State), c + m = d → s.core.ptrs 38 = (c : ℤ) →
      (∀ c' : ℕ, c' < c → s.core.mem (dst + c') = x c') →
      F11 {20, 38} {12} (fun z => dst ≤ z ∧ z < dst + d) (fun _ => False) s₀ s → s.core.pc = 474 →
      s.halted = false →
      ∃ u, u ≤ m * 7 ∧ (run Q s detTape u).core.pc = 474 ∧ (run Q s detTape u).halted = false ∧
        (run Q s detTape u).work = s.work + u ∧
        ((run Q s detTape u).core.ptrs 38 = (d : ℤ) ∧
          (∀ c' : ℕ, c' < d → (run Q s detTape u).core.mem (dst + c') = x c') ∧
          F11 {20, 38} {12} (fun z => dst ≤ z ∧ z < dst + d) (fun _ => False) s₀ (run Q s detTape u)) := by
  intro m c s hm i38 iC iF hpc hh
  refine loop11 (Q := Q) (H := 474) (fun (c : ℕ) (s : State) => s.core.ptrs 38 = (c : ℤ) ∧
      (∀ c' : ℕ, c' < c → s.core.mem (dst + c') = x c') ∧
      F11 {20, 38} {12} (fun z => dst ≤ z ∧ z < dst + d) (fun _ => False) s₀ s) d 7 ?_ m c s hm
      ⟨i38, iC, iF⟩ hpc hh
  intro c s hc ⟨i38, iC, iF⟩ hpc hh
  have q48 := (iF.1 48 (by decide)).trans h48
  have q49 := (iF.1 49 (by decide)).trans h49
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, _⟩ := tc_step Q c0 Cb K Cp X3 hE (x c) s hpc hh
    ((iF.1 0 (by decide)).trans h0) ((iF.1 1 (by decide)).trans h1) ((iF.1 2 (by decide)).trans h2)
    (by rw [q48, i38, iF.2.2.1 _ (by rintro ⟨h1, h2⟩; omega)]; exact hx c hc)
    (by rw [i38, (iF.1 4 (by decide)).trans h4]; exact_mod_cast hc)
  refine ⟨7, le_rfl, g1, g2, g11, by rw [g4, i38]; push_cast; ring, fun c' hc' => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
    · rw [g9 _ (by rw [q49, i38]; omega), iC c' hc']
    · rw [show dst + ((c' : ℕ) : ℤ) = s.core.ptrs 49 + s.core.ptrs 38 by rw [q49, i38], g8]
  · exact f11_trans iF ⟨fun y hy => g5 y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy),
      fun y hy => g7 y (by rintro rfl; simp at hy), fun z hz => g9 z (by
        rw [q49, i38]; rintro rfl; exact hz ⟨by omega, by omega⟩), fun z _ => by rw [g10]⟩

/-- **Phase A6.** Copy the `n` points into `W_T`: row `i` at `b_T + 1 + i d'`. -/
lemma phaseA6 (n d dp : ℕ) (hd : d ≤ dp) (rbB bT : ℤ) (x : ℕ → ℕ → ℝ) (s : State) (hpc : s.core.pc = 468)
    (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2)
    (h3 : s.core.ptrs 3 = n) (h4 : s.core.ptrs 4 = d) (h5 : s.core.ptrs 5 = dp) (h9 : s.core.ptrs 9 = 0)
    (h15 : s.core.ptrs 15 = rbB) (h46 : s.core.ptrs 46 = bT) (h47 : s.core.ptrs 47 = 1)
    (hrb : ∀ i : ℕ, i < n → s.integerMemory (rbB + i) = 1 + (i : ℤ) * d)
    (hx : ∀ i c : ℕ, i < n → c < d → s.core.mem (1 + ((i * d + c : ℕ) : ℤ)) = x i c)
    (hsep : 1 + ((n * d : ℕ) : ℤ) ≤ bT) :
    ∃ u, u ≤ n * (11 + 7 * d) + 1 ∧ (run Q s detTape u).core.pc = 485 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (∀ i c : ℕ, i < n → c < d → (run Q s detTape u).core.mem (bT + 1 + ((i * dp + c : ℕ) : ℤ)) = x i c) ∧
      F11 {9, 20, 38, 47, 48, 49} {12} (fun z => ∃ i : ℕ, i < n ∧ bT + 1 + (i : ℤ) * dp ≤ z ∧ z < bT + 1 + (i : ℤ) * dp + d) (fun _ => False)
        s (run Q s detTape u) := by
  obtain ⟨u1, hu1, a1, a2, a3, a4, a5, aC, aF⟩ := loop11 (Q := Q) (H := 468)
    (fun (i : ℕ) (st : State) => st.core.ptrs 9 = (i : ℤ) ∧ st.core.ptrs 47 = 1 + (i : ℤ) * ((dp : ℤ) - 1) ∧
      (∀ i' c : ℕ, i' < i → c < d → st.core.mem (bT + 1 + ((i' * dp + c : ℕ) : ℤ)) = x i' c) ∧
      F11 {9, 20, 38, 47, 48, 49} {12} (fun z => ∃ i : ℕ, i < n ∧ bT + 1 + (i : ℤ) * dp ≤ z ∧ z < bT + 1 + (i : ℤ) * dp + d) (fun _ => False)
        s st) n (11 + 7 * d)
    (fun i st hi ⟨i9, i47, iC, iF⟩ hpc hh => by
      have q0 := (iF.1 0 (by decide)).trans h0
      have q1 := (iF.1 1 (by decide)).trans h1
      have q2 := (iF.1 2 (by decide)).trans h2
      have hrow : (i : ℤ) * dp + dp ≤ (n : ℤ) * dp := by
        have h := Nat.mul_le_mul_right dp (show i + 1 ≤ n from hi)
        rw [add_mul, one_mul] at h; exact_mod_cast h
      have hsrc : (i : ℤ) * d + d ≤ (n : ℤ) * d := by
        have h := Nat.mul_le_mul_right d (show i + 1 ≤ n from hi)
        rw [add_mul, one_mul] at h; exact_mod_cast h
      have hdz : (d : ℤ) ≤ dp := by exact_mod_cast hd
      have hip : (0 : ℤ) ≤ (i : ℤ) * dp := by positivity
      have hsep' : 1 + (n : ℤ) * d ≤ bT := by push_cast at hsep; exact hsep
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, _⟩ := ti_head Q c0 Cb K Cp X3 hE (1 + (i : ℤ) * d) st
        hpc hh q0 q1 q2 (by rw [(iF.1 15 (by decide)).trans h15, i9, iF.2.2.2 _ id]; exact hrb i hi)
        (by rw [i9, (iF.1 3 (by decide)).trans h3]; exact_mod_cast hi)
      set s1 := run Q st detTape 6 with hs1
      have e49 : s1.core.ptrs 49 = bT + 1 + (i : ℤ) * dp := by
        rw [b6, (iF.1 46 (by decide)).trans h46, i47, i9]; ring
      obtain ⟨u2, hu2, c1, c2, c3, c4, cC, cF⟩ := tc_loop Q c0 Cb K Cp X3 hE d (1 + (i : ℤ) * d)
        (bT + 1 + (i : ℤ) * dp) (x i) s1 ((b7 0 (by decide) (by decide) (by decide) (by decide)).trans q0)
        ((b7 1 (by decide) (by decide) (by decide) (by decide)).trans q1)
        ((b7 2 (by decide) (by decide) (by decide) (by decide)).trans q2)
        ((b7 4 (by decide) (by decide) (by decide) (by decide)).trans ((iF.1 4 (by decide)).trans h4)) b5 e49
        (fun c hc => by
          have hcz : (c : ℤ) < d := by exact_mod_cast hc
          rw [b9, iF.2.2.1 _ (by
            rintro ⟨i', -, h, -⟩
            have : (0 : ℤ) ≤ (i' : ℤ) * dp := by positivity
            linarith), ← hx i c hi hc]; congr 1; push_cast; ring)
        (Or.inl (by linarith)) d 0 s1 (by omega) (by rw [b4]; simp) (fun c' h => absurd h (by omega))
        (f11_refl _ _ _ _ _) b1 b2
      set s2 := run Q s1 detTape u2 with hs2
      have P21 : ∀ y, y ≠ 20 → y ≠ 38 → s2.core.ptrs y = s1.core.ptrs y := fun y a b => cF.1 y (by simp [a, b])
      obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, _⟩ := tc_exit Q c0 Cb K Cp X3 hE s2 c1 c2
        ((P21 0 (by decide) (by decide)).trans ((b7 0 (by decide) (by decide) (by decide) (by decide)).trans q0))
        ((P21 1 (by decide) (by decide)).trans ((b7 1 (by decide) (by decide) (by decide) (by decide)).trans q1))
        ((P21 2 (by decide) (by decide)).trans ((b7 2 (by decide) (by decide) (by decide) (by decide)).trans q2))
        (by rw [c4, P21 4 (by decide) (by decide), b7 4 (by decide) (by decide) (by decide) (by decide),
          (iF.1 4 (by decide)).trans h4])
      refine ⟨6 + u2 + 5, by omega, ?_⟩
      rw [run_add, run_add, ← hs1, ← hs2]
      refine ⟨d1, d2, by rw [d9, c3, b11]; ring, ?_, ?_, ?_, ?_⟩
      · rw [d3, P21 9 (by decide) (by decide), b7 9 (by decide) (by decide) (by decide) (by decide), i9]
        push_cast; ring
      · rw [d4, P21 47 (by decide) (by decide), b7 47 (by decide) (by decide) (by decide) (by decide), i47,
          P21 5 (by decide) (by decide), b7 5 (by decide) (by decide) (by decide) (by decide),
          (iF.1 5 (by decide)).trans h5]
        push_cast; ring
      · intro i' c hi' hc
        rw [d7]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
        · have k1 : (i' : ℤ) * dp + dp ≤ (i : ℤ) * dp := by
            have h := Nat.mul_le_mul_right dp (show i' + 1 ≤ i from hi')
            rw [add_mul, one_mul] at h; exact_mod_cast h
          have hcz : (c : ℤ) < d := by exact_mod_cast hc
          rw [cF.2.2.1 _ (by rintro ⟨h1, h2⟩; push_cast at h1; linarith), b9]
          exact iC i' c hi' hc
        · rw [show bT + 1 + ((i' * dp + c : ℕ) : ℤ) = bT + 1 + (i' : ℤ) * dp + (c : ℤ) by push_cast; ring]
          exact cC c hc
      · refine f11_trans iF ⟨fun y hy => ?_, fun y hy => ?_, fun z hz => ?_, fun z _ => by rw [d8, cF.2.2.2 z id, b10]⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          obtain ⟨y9, y20, y38, y47, y48, y49⟩ := hy
          rw [d5 y y9 y47, P21 y y20 y38, b7 y y20 y38 y48 y49]
        · rw [d6, cF.2.1 y (by simpa using hy), b8]
        · rw [d7, cF.2.2.1 z (by rintro ⟨h1, h2⟩; exact hz ⟨i, hi, h1, h2⟩), b9])
    n 0 s (by omega) ⟨by rw [h9]; simp, by rw [h47]; simp, fun i' c h => absurd h (by omega), f11_refl _ _ _ _ _⟩
    hpc hh
  set s1 := run Q s detTape u1 with hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, _⟩ := ti_exit Q c0 Cb K Cp X3 hE s1 a1 a2 ((aF.1 0 (by decide)).trans h0)
    ((aF.1 1 (by decide)).trans h1) ((aF.1 2 (by decide)).trans h2) (by rw [a4, (aF.1 3 (by decide)).trans h3])
  refine ⟨u1 + 1, by omega, ?_⟩
  rw [run_add, ← hs1]
  refine ⟨e1, e2, by rw [e7, a3]; ring, fun i c hi hc => by rw [e5]; exact aC i c hi hc, ?_⟩
  exact f11_trans aF ⟨fun y _ => by rw [e3], fun y _ => by rw [e4], fun z _ => by rw [e5], fun z _ => by rw [e6]⟩

end DetANN.Thm11

-- ===== T11_PreAF =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

set_option maxHeartbeats 2000000 in
/-- **Phase A.** -/
lemma outer_pre_phase_a (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) (s : State) (hpc : s.core.pc = 0)
    (hh : s.halted = false) (hp0 : s.core.ptrs 0 = 0) (hi0 : s.integerMemory 0 = n)
    (hi1 : s.integerMemory 1 = d) (hm0 : s.core.mem 0 = ε) :
    ∃ (u : ℕ) (wB : ℤ), u ≤ TA c0 n d ε ∧
      (run Q s detTape u).core.pc = 485 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 0 = 0 ∧ (run Q s detTape u).core.ptrs 1 = 1 ∧
      (run Q s detTape u).core.ptrs 2 = 2 ∧ (run Q s detTape u).core.ptrs 3 = n ∧
      (run Q s detTape u).core.ptrs 4 = d ∧ (run Q s detTape u).core.ptrs 5 = ((dpOf d : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 6 = Nat.clog 2 d ∧ (run Q s detTape u).core.ptrs 7 = walkLen ε ∧
      (run Q s detTape u).core.ptrs 8 = ((16 ^ walkLen ε : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 15 = 64 ∧ (run Q s detTape u).core.ptrs 36 = wB ∧
      (run Q s detTape u).core.ptrs 40 = wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 45 = RTA c0 n d ε ∧
      (run Q s detTape u).core.ptrs 46 =
        max (wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) + ((dpOf d : ℕ) : ℤ)) (1 + n * d) + 1 + RTA c0 n d ε ∧
      (run Q s detTape u).core.regs 0 = ε ∧ (run Q s detTape u).core.regs 2 = tauOf ε ∧
      (run Q s detTape u).core.regs 4 = ε * (1 / 100) ∧
      (∀ i : ℕ, i < n → (run Q s detTape u).integerMemory (64 + i) = 1 + (i : ℤ) * d) ∧
      AllW (run Q s detTape u) (Nat.clog 2 d) (walkLen ε) wB (dpOf d) ∧ 64 + (n : ℤ) ≤ wB ∧
      (∀ bT, (run Q s detTape u).core.ptrs 46 = bT →
        (run Q s detTape u).core.mem bT = tauOf ε ∧
        (run Q s detTape u).integerMemory bT = n ∧ (run Q s detTape u).integerMemory (bT + 1) = (dpOf d : ℕ) ∧
        (∀ i c : ℕ, i < n → c < d → (run Q s detTape u).core.mem (bT + 1 + ((i * dpOf d + c : ℕ) : ℤ)) =
          s.core.mem (1 + ((i * d + c : ℕ) : ℤ))) ∧
        (∀ z, z ≠ bT → ¬ (∃ i : ℕ, i < n ∧ bT + 1 + (i : ℤ) * (dpOf d : ℕ) ≤ z ∧ z < bT + 1 + (i : ℤ) * (dpOf d : ℕ) + d) →
          (run Q s detTape u).core.mem z = s.core.mem z) ∧
        (∀ z, ¬ (64 ≤ z ∧ z < wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ)) → z ≠ bT → z ≠ bT + 1 →
          (run Q s detTape u).integerMemory z = s.integerMemory z)) ∧
      (∀ y, y ∉ Finset.Icc 1 49 → (run Q s detTape u).core.ptrs y = s.core.ptrs y) ∧
      (∀ y, y ∉ Finset.range 17 → (run Q s detTape u).core.regs y = s.core.regs y) := by
  obtain ⟨u1, wB, hu1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a36, a40, a41, ar0, ar2,
    ar4, aRB, aW, hnb, aP, aR, aM, aI⟩ := outer_pre_tables Q c0 Cb K Cp X3 hE n d hn ε hε s hpc hh hp0 hi0 hi1 hm0
  set s1 := run Q s detTape u1 with hs1
  set k := Nat.clog 2 d with hk
  set dp := 2 ^ k with hdp
  set W16 := 16 ^ walkLen ε with hW16
  set wLB : ℤ := wB + ((dp * W16 : ℕ) : ℤ) with hwLB
  -- A5a
  obtain ⟨u2, hu2, b1, b2, b3, b9, b41, b42, b44, b45, bF⟩ := phaseA5a Q c0 Cb K Cp X3 hE n d dp k
    (wLB + ((dp : ℕ) : ℤ)) (tauOf ε) s1 a1 a2 a4 a5 a6 a7 a8 a9 a10 a13 a14 a41 ar2
  set s2 := run Q s1 detTape u2 with hs2
  have p2 : ∀ y, y ∉ ({9, 12, 41, 42, 43, 44, 45} : Finset ℕ) → s2.core.ptrs y = s1.core.ptrs y := bF.1
  set Ev : ℤ := max (wLB + ((dp : ℕ) : ℤ)) (1 + n * d) + 1 with hEv
  -- A5b
  obtain ⟨u3, hu3, c1, c2, c3, c9, c45, c46, c47, cm, ci0, ci1, cF⟩ := phaseA5b Q c0 Cb K Cp X3 hE n dp
    (2 ^ JA c0 n d ε) Ev ((n : ℤ) + (dp : ℕ) + 3) (tauOf ε) s2 b1 b2 ((p2 0 (by decide)).trans a4)
    ((p2 1 (by decide)).trans a5) ((p2 2 (by decide)).trans a6) ((p2 3 (by decide)).trans a7)
    ((p2 5 (by decide)).trans a9) b9 b41 b44 (by rw [b45] <;> push_cast <;> ring) (by rw [bF.2.1 2 (by simp), ar2])
  set s3 := run Q s2 detTape u3 with hs3
  set bT : ℤ := Ev + ((n : ℤ) + (dp : ℕ) + 3) * 2 ^ (2 ^ JA c0 n d ε) with hbT
  have p3 : ∀ y, y ∉ ({9, 20, 45, 46, 47} : Finset ℕ) → s3.core.ptrs y = s2.core.ptrs y := cF.1
  have hEv1 : 1 + ((n * d : ℕ) : ℤ) < Ev := by
    have := le_max_right (wLB + ((dp : ℕ) : ℤ)) (1 + n * d); push_cast; (first | omega | linarith)
  have hRT0 : (0 : ℤ) ≤ ((n : ℤ) + (dp : ℕ) + 3) * 2 ^ (2 ^ JA c0 n d ε) := by positivity
  have hdd : d ≤ dp := Nat.le_pow_clog (by norm_num) d
  -- A6
  obtain ⟨u4, hu4, d1, d2, d3, dR, dF⟩ := phaseA6 Q c0 Cb K Cp X3 hE n d dp hdd 64 bT
    (fun i c => s.core.mem (1 + ((i * d + c : ℕ) : ℤ))) s3 c1 c2
    ((p3 0 (by decide)).trans ((p2 0 (by decide)).trans a4)) ((p3 1 (by decide)).trans ((p2 1 (by decide)).trans a5))
    ((p3 2 (by decide)).trans ((p2 2 (by decide)).trans a6)) ((p3 3 (by decide)).trans ((p2 3 (by decide)).trans a7))
    ((p3 4 (by decide)).trans ((p2 4 (by decide)).trans a8)) ((p3 5 (by decide)).trans ((p2 5 (by decide)).trans a9))
    c9 ((p3 15 (by decide)).trans ((p2 15 (by decide)).trans a15)) c46 c47
    (fun i hi => by
      have hiz : (64 : ℤ) + i < bT := by
        have : (i : ℤ) < n := by exact_mod_cast hi
        have : 64 + (n : ℤ) ≤ wLB + dp := by
          have : (0 : ℤ) ≤ ((dp * W16 : ℕ) : ℤ) := by positivity
          have : (0 : ℤ) ≤ ((dp : ℕ) : ℤ) := by positivity
          (first | omega | linarith)
        have := le_max_left (wLB + ((dp : ℕ) : ℤ)) (1 + n * d)
        rw [hbT, hEv]; (first | omega | linarith)
      rw [cF.2.2.2 _ (by rintro (h | h) <;> (first | omega | linarith)), bF.2.2.2 _ id]
      exact aRB i hi)
    (fun i c hi hc => by
      have hz : 1 + ((i * d + c : ℕ) : ℤ) < Ev := by
        have : i * d + c < n * d := by
          have := Nat.mul_le_mul_right d (show i + 1 ≤ n from hi); rw [add_mul, one_mul] at this; omega
        have : ((i * d + c : ℕ) : ℤ) < ((n * d : ℕ) : ℤ) := by exact_mod_cast this
        (first | omega | linarith)
      rw [cF.2.2.1 _ (by intro h; rw [hbT] at h; (first | omega | linarith)), bF.2.2.1 _ id, aM])
    (by rw [hbT]; (first | omega | linarith))
  set s4 := run Q s3 detTape u4 with hs4
  have p4 : ∀ y, y ∉ ({9, 20, 38, 47, 48, 49} : Finset ℕ) → s4.core.ptrs y = s3.core.ptrs y := dF.1
  have v : ∀ y, y ∉ ({9, 12, 20, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49} : Finset ℕ) →
      s4.core.ptrs y = s1.core.ptrs y := fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [p4 y (by simp; omega), p3 y (by simp; omega), p2 y (by simp; omega)]
  have e46 : s4.core.ptrs 46 = bT := by rw [p4 46 (by decide), c46]
  refine ⟨u1 + u2 + u3 + u4, wB, ?_, ?_⟩
  · have := hu1; have := hu2; have := hu3; have := hu4; unfold TA; simp only [JA, dpOf, tauOf, ← hk, ← hdp, ← hW16] at *; omega
  rw [run_add, run_add, run_add, ← hs1, ← hs2, ← hs3, ← hs4]
  refine ⟨d1, d2, by rw [d3, c3, b3, a3]; ring, by rw [v 0 (by decide), a4], by rw [v 1 (by decide), a5],
    by rw [v 2 (by decide), a6], by rw [v 3 (by decide), a7], by rw [v 4 (by decide), a8],
    by rw [v 5 (by decide), a9], by rw [v 6 (by decide), a10], by rw [v 7 (by decide), a11],
    by rw [v 8 (by decide), a12], by rw [v 15 (by decide), a15], by rw [v 36 (by decide), a36],
    by rw [v 40 (by decide), a40], by rw [p4 45 (by decide), c45], by rw [e46], ?_, ?_, ?_, fun i hi => ?_, ?_, hnb,
    fun bT' hbT' => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [dF.2.1 0 (by simp), cF.2.1 0 (by simp), bF.2.1 0 (by simp), ar0]
  · rw [dF.2.1 2 (by simp), cF.2.1 2 (by simp), bF.2.1 2 (by simp), ar2]
  · rw [dF.2.1 4 (by simp), cF.2.1 4 (by simp), bF.2.1 4 (by simp), ar4]
  · have hiz : (64 : ℤ) + i < bT := by
      have : (i : ℤ) < n := by exact_mod_cast hi
      have : 64 + (n : ℤ) ≤ wLB + dp := by
        have : (0 : ℤ) ≤ ((dp * W16 : ℕ) : ℤ) := by positivity
        have : (0 : ℤ) ≤ ((dp : ℕ) : ℤ) := by positivity
        (first | omega | linarith)
      have := le_max_left (wLB + ((dp : ℕ) : ℤ)) (1 + n * d)
      rw [hbT, hEv]; (first | omega | linarith)
    rw [dF.2.2.2 _ id, cF.2.2.2 _ (by rintro (h | h) <;> (first | omega | linarith)), bF.2.2.2 _ id]; exact aRB i hi
  · intro v' hv' hvv c' hc'
    have hW := aW v' hv' hvv c' hc'
    have hz : wB + ((v' * 16 ^ walkLen ε : ℕ) : ℤ) + (c' : ℤ) < bT := by
      have : v' * W16 + c' < dp * W16 := by
        have hc'' : c' < W16 := hc'
        have := Nat.mul_le_mul_right W16 (show v' + 1 ≤ dp from hvv); rw [add_mul, one_mul] at this; omega
      have : ((v' * 16 ^ walkLen ε : ℕ) : ℤ) + c' < ((dp * W16 : ℕ) : ℤ) := by exact_mod_cast this
      have := le_max_left (wLB + ((dp : ℕ) : ℤ)) (1 + n * d)
      have : (0 : ℤ) ≤ ((dp : ℕ) : ℤ) := by positivity
      rw [hbT, hEv]; (first | omega | linarith)
    rw [dF.2.2.2 _ id, cF.2.2.2 _ (by rintro (h | h) <;> (first | omega | linarith)), bF.2.2.2 _ id]; exact hW
  · rw [e46] at hbT'; subst hbT'
    refine ⟨by
      rw [dF.2.2.1 _ (by
        rintro ⟨i', -, h, -⟩
        have : (0 : ℤ) ≤ (i' : ℤ) * ((dp : ℕ) : ℤ) := by positivity
        (first | omega | linarith))]; exact cm, by rw [dF.2.2.2 _ id]; exact ci0,
      by rw [dF.2.2.2 _ id]; exact ci1, fun i c hi hc => dR i c hi hc, fun z hz1 hz2 => ?_, fun z hz1 hz2 hz3 => ?_⟩
    · rw [dF.2.2.1 z hz2, cF.2.2.1 z hz1, bF.2.2.1 z id, aM]
    · rw [dF.2.2.2 z id, cF.2.2.2 z (by rintro (h | h) <;> contradiction), bF.2.2.2 z id, aI z hz1]
  · rw [dF.1 y (by simp at hy ⊢ <;> omega), cF.1 y (by simp at hy ⊢ <;> omega), bF.1 y (by simp at hy ⊢ <;> omega), aP y hy]
  · rw [dF.2.1 y (by simp at hy ⊢ <;> omega), cF.2.1 y (by simp at hy ⊢ <;> omega), bF.2.1 y (by simp at hy ⊢ <;> omega),
      aR y (by simp at hy ⊢ <;> omega)]

end DetANN.Thm11

theorem solution : type_of% @DetANN.Thm11.outer_pre_phase_a := @DetANN.Thm11.outer_pre_phase_a
