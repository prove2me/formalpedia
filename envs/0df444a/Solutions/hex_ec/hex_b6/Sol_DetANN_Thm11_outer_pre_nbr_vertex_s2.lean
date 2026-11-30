-- Prove2me | solution 1 for DetANN.Thm11.outer_pre_nbr_vertex_s2
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T10:09:11.268308+00:00
-- url     : https://prove2.me/submissions/3b585e2f-04aa-4fbe-9dd4-b8fce583f9f9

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

/-- Offset of piece 3. -/
def o3 (B : Blocks) : ℕ := 39 + 14 + 58

/-- Offset of piece 4. -/
def o4 (B : Blocks) : ℕ := 39 + 14 + 58 + B.Lm

/-- Offset of piece 5. -/
def o5 (B : Blocks) : ℕ := 39 + 14 + 58 + B.Lm + 9

/-- Offset of piece 6. -/
def o6 (B : Blocks) : ℕ := 39 + 14 + 58 + B.Lm + 9 + 14

/-- Offset of piece 7. -/
def o7 (B : Blocks) : ℕ := 39 + 14 + 58 + B.Lm + 9 + 14 + 82

end Blocks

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

lemma emb_opre1 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre1 c0 Cb K Cp X3) 60 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h))))))))))))))
  simpa only [List.length_append, len_opre0, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_opre2 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre2 c0 Cb K Cp X3) 120 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h)))))))))))))
  simpa only [List.length_append, len_opre0, len_opre1, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_opre3 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre3 c0 Cb K Cp X3) 180 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h))))))))))))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre2, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_opre4 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre4 c0 Cb K Cp X3) 240 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h)))))))))))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre2, len_opre3, Nat.zero_add, Nat.reduceAdd] using h2

lemma emb_opre5 (c0 Cb K Cp X3 : ℕ) :
    Embeds (outerPreMain c0 Cb K Cp X3) (opre5 c0 Cb K Cp X3) 300 := by
  have h : Embeds (outerPreMain c0 Cb K Cp X3) (opre0 c0 Cb K Cp X3 ++ opre1 c0 Cb K Cp X3 ++ opre2 c0 Cb K Cp X3 ++ opre3 c0 Cb K Cp X3 ++ opre4 c0 Cb K Cp X3 ++ opre5 c0 Cb K Cp X3 ++ opre6 c0 Cb K Cp X3 ++ opre7 c0 Cb K Cp X3 ++ opre8 c0 Cb K Cp X3 ++ reloc ⟨485, 100, 100, 46, 50, 1299⟩ (pre (c0 : ℚ) 0) ++ opre9 c0 Cb K Cp X3 ++ opre10 c0 Cb K Cp X3 ++ reloc ⟨1390, 200, 200, 46, 50, 1550⟩ (ev 0) ++ opre11 c0 Cb K Cp X3 ++ opre12 c0 Cb K Cp X3) 0 := emb_of_eq rfl
  have h2 := embeds_app_right (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (embeds_app_left (h))))))))))
  simpa only [List.length_append, len_opre0, len_opre1, len_opre2, len_opre3, len_opre4, Nat.zero_add, Nat.reduceAdd] using h2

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

-- ===== T11_Norm =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

section Norm

variable (Q : Program) (A B r : ℕ)

/-- The shape of the generated `…_sub` lemma (`m₂ ≤ r`: `r := r - m₂`, back to `A`). -/
def NSub : Prop := ∀ s : State, s.core.pc = A → s.halted = false → s.core.ptrs 0 = 0 → s.core.ptrs 1 = 1 →
  s.core.ptrs 2 = 2 → s.core.ptrs 11 ≤ s.core.ptrs r →
  (run Q s detTape 3).core.pc = A ∧ (run Q s detTape 3).halted = false ∧
    (run Q s detTape 3).core.ptrs r = s.core.ptrs r - s.core.ptrs 11 ∧
    (∀ x, x ≠ r → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
    (run Q s detTape 3).core.regs = s.core.regs ∧ (run Q s detTape 3).core.mem = s.core.mem ∧
    (run Q s detTape 3).integerMemory = s.integerMemory ∧ (run Q s detTape 3).work = s.work + 3 ∧
    cellsWritten Q s 3 = ∅

/-- The shape of the generated `…_ab` lemma (`r < m₂`: on to `B`). -/
def NAB : Prop := ∀ s : State, s.core.pc = A → s.halted = false → s.core.ptrs 0 = 0 → s.core.ptrs 1 = 1 →
  s.core.ptrs 2 = 2 → s.core.ptrs r < s.core.ptrs 11 →
  (run Q s detTape 2).core.pc = B ∧ (run Q s detTape 2).halted = false ∧
    (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
    (run Q s detTape 2).core.regs = s.core.regs ∧ (run Q s detTape 2).core.mem = s.core.mem ∧
    (run Q s detTape 2).integerMemory = s.integerMemory ∧ (run Q s detTape 2).work = s.work + 2 ∧
    cellsWritten Q s 2 = ∅

/-- The shape of the generated `…_add` lemma (`r < 0`: `r := r + m₂`, back to `B`). -/
def NAdd : Prop := ∀ s : State, s.core.pc = B → s.halted = false → s.core.ptrs 0 = 0 → s.core.ptrs 1 = 1 →
  s.core.ptrs 2 = 2 → s.core.ptrs r < 0 →
  (run Q s detTape 3).core.pc = B ∧ (run Q s detTape 3).halted = false ∧
    (run Q s detTape 3).core.ptrs r = s.core.ptrs r + s.core.ptrs 11 ∧
    (∀ x, x ≠ r → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
    (run Q s detTape 3).core.regs = s.core.regs ∧ (run Q s detTape 3).core.mem = s.core.mem ∧
    (run Q s detTape 3).integerMemory = s.integerMemory ∧ (run Q s detTape 3).work = s.work + 3 ∧
    cellsWritten Q s 3 = ∅

/-- The result of a normalization: at `pc` with `ptr r = w`, nothing else changed. -/
def NRes (pc : ℕ) (w : ℤ) (s s' : State) (u : ℕ) : Prop :=
  s'.core.pc = pc ∧ s'.halted = false ∧ s'.work = s.work + u ∧ s'.core.ptrs r = w ∧
    F11 {r} ∅ (fun _ => False) (fun _ => False) s s'

variable {Q A B r}

lemma nsub_loop (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hr2 : r ≠ 2) (hr11 : r ≠ 11) (hS : NSub Q A r)
    (hB : NAB Q A B r) (M w : ℤ) (hw : w < M) :
    ∀ (q : ℕ) (s : State), s.core.pc = A → s.halted = false → s.core.ptrs 0 = 0 → s.core.ptrs 1 = 1 →
      s.core.ptrs 2 = 2 → s.core.ptrs 11 = M → s.core.ptrs r = w + q * M → (0 < q → 0 ≤ w) →
      NRes r B w s (run Q s detTape (3 * q + 2)) (3 * q + 2) := by
  intro q
  induction q with
  | zero =>
    intro s hpc hh h0 h1 h2 h11 hv _
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ := hB s hpc hh h0 h1 h2 (by rw [hv, h11]; simpa using hw)
    exact ⟨a1, a2, a7, by rw [a3, hv]; simp, ⟨fun y _ => by rw [a3], fun y _ => by rw [a4],
      fun z _ => by rw [a5], fun z _ => by rw [a6]⟩⟩
  | succ q ih =>
    intro s hpc hh h0 h1 h2 h11 hv hq
    have hw0 := hq (Nat.succ_pos q)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, _⟩ := hS s hpc hh h0 h1 h2 (by
      rw [hv, h11]; push_cast; nlinarith)
    set s1 := run Q s detTape 3
    have b := ih s1 a1 a2 (by rw [a4 0 (Ne.symm hr0), h0]) (by rw [a4 1 (Ne.symm hr1), h1])
      (by rw [a4 2 (Ne.symm hr2), h2]) (by rw [a4 11 (Ne.symm hr11), h11])
      (by rw [a3, hv, h11]; push_cast; ring) (fun _ => hw0)
    obtain ⟨b1, b2, b3, b4, bF⟩ := b
    have e : 3 * (q + 1) + 2 = 3 + (3 * q + 2) := by ring
    rw [e, run_add]
    refine ⟨b1, b2, by rw [b3, a8]; ring, b4, f11_trans ⟨fun y hy => a4 y (by simpa using hy),
      fun y _ => by rw [a5], fun z _ => by rw [a6], fun z _ => by rw [a7]⟩ bF⟩

lemma nadd_loop (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hr2 : r ≠ 2) (hr11 : r ≠ 11) (hD : NAdd Q B r)
    (M w : ℤ) (hw0 : 0 ≤ w) (hwM : w < M) :
    ∀ (q : ℕ) (s : State), s.core.pc = B → s.halted = false → s.core.ptrs 0 = 0 → s.core.ptrs 1 = 1 →
      s.core.ptrs 2 = 2 → s.core.ptrs 11 = M → s.core.ptrs r = w - q * M →
      NRes r B w s (run Q s detTape (3 * q)) (3 * q) := by
  intro q
  induction q with
  | zero =>
    intro s hpc hh h0 h1 h2 h11 hv
    exact ⟨hpc, hh, by simp [run_zero], by rw [run_zero, hv]; simp, f11_refl _ _ _ _ _⟩
  | succ q ih =>
    intro s hpc hh h0 h1 h2 h11 hv
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, _⟩ := hD s hpc hh h0 h1 h2 (by
      rw [hv]; push_cast; nlinarith)
    set s1 := run Q s detTape 3
    obtain ⟨b1, b2, b3, b4, bF⟩ := ih s1 a1 a2 (by rw [a4 0 (Ne.symm hr0), h0]) (by rw [a4 1 (Ne.symm hr1), h1])
      (by rw [a4 2 (Ne.symm hr2), h2]) (by rw [a4 11 (Ne.symm hr11), h11])
      (by rw [a3, hv, h11]; push_cast; ring)
    have e : 3 * (q + 1) = 3 + 3 * q := by ring
    rw [e, run_add]
    refine ⟨b1, b2, by rw [b3, a8]; ring, b4, f11_trans ⟨fun y hy => a4 y (by simpa using hy),
      fun y _ => by rw [a5], fun z _ => by rw [a6], fun z _ => by rw [a7]⟩ bF⟩

/-- **The normalization.** From `A` with `ptr r = v`, `-2 m₂ < v < 3 m₂`, to `B` with
`ptr r = v mod m₂`, in at most 15 steps. -/
lemma norm_AB (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hr2 : r ≠ 2) (hr11 : r ≠ 11) (hS : NSub Q A r)
    (hB : NAB Q A B r) (hD : NAdd Q B r) (M v : ℤ) (hM : 0 < M) (hlo : -2 * M < v) (hhi : v < 3 * M)
    (s : State) (hpc : s.core.pc = A) (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0)
    (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2) (h11 : s.core.ptrs 11 = M) (hv : s.core.ptrs r = v) :
    ∃ u, u ≤ 15 ∧ NRes r B (v % M) s (run Q s detTape u) u := by
  have hm0 : 0 ≤ v % M := Int.emod_nonneg _ hM.ne'
  have hmM : v % M < M := Int.emod_lt_of_pos _ hM
  have hdiv := Int.emod_add_mul_ediv v M
  rcases le_or_gt 0 v with hv0 | hv0
  · -- subtract `q = v / M` times
    have hq0 : 0 ≤ v / M := Int.ediv_nonneg hv0 hM.le
    have hq2 : v / M ≤ 2 := by
      by_contra h
      push_neg at h
      nlinarith
    obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = v / M := ⟨(v / M).toNat, Int.toNat_of_nonneg hq0⟩
    obtain ⟨a1, a2, a3, a4, aF⟩ := nsub_loop hr0 hr1 hr2 hr11 hS hB M (v % M) hmM q s hpc hh h0 h1 h2 h11
      (by rw [hv, hq]; linarith [hdiv]) (fun _ => hm0)
    exact ⟨3 * q + 2, by omega, a1, a2, a3, a4, aF⟩
  · -- one pass of the first loop, then add `q = -(v / M)` times
    obtain ⟨a1, a2, a3, a4, aF⟩ := nsub_loop hr0 hr1 hr2 hr11 hS hB M v (by linarith) 0 s hpc hh h0 h1 h2 h11
      (by rw [hv]; simp) (fun h => absurd h (by norm_num))
    set s1 := run Q s detTape (3 * 0 + 2)
    have hq0 : v / M < 0 := by
      by_contra h
      push_neg at h
      nlinarith
    have hq2 : -2 ≤ v / M := by
      by_contra h
      push_neg at h
      have : v / M ≤ -3 := by omega
      nlinarith
    obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = -(v / M) := ⟨(-(v / M)).toNat, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨b1, b2, b3, b4, bF⟩ := nadd_loop hr0 hr1 hr2 hr11 hD M (v % M) hm0 hmM q s1 a1 a2
      (by rw [aF.1 0 (by simpa using Ne.symm hr0), h0]) (by rw [aF.1 1 (by simpa using Ne.symm hr1), h1])
      (by rw [aF.1 2 (by simpa using Ne.symm hr2), h2]) (by rw [aF.1 11 (by simpa using Ne.symm hr11), h11])
      (by rw [a4, hq]; linarith [hdiv])
    refine ⟨3 * 0 + 2 + 3 * q, by omega, ?_⟩
    rw [run_add]
    exact ⟨b1, b2, by rw [b3, a3]; ring, b4, f11_trans aF bF⟩

end Norm

end DetANN.Thm11

-- ===== T11_NormGen =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

/-- The normalization block at `A` for pointer `r` (modulus in pointer 11). -/
def normBlk (A r : ℕ) : Program :=
  [ .core (.pjle 11 r (A + 2)), .core (.pjle 0 0 (A + 4)), .pointerSub r r 11, .core (.pjle 0 0 A),
    .core (.pjle 0 r (A + 7)), .pointerAdd r r 11, .core (.pjle 0 0 (A + 4)) ]

lemma emb_normBlk {Q B : Program} {off k A r : ℕ} (hE : Embeds Q B off) (hA : off + k = A)
    (h : ∀ i, i < 7 → B[k + i]? = (normBlk A r)[i]?) : Embeds Q (normBlk A r) A := by
  intro i x hx
  have hi : i < 7 := by
    have := (List.getElem?_eq_some_iff.1 hx).1; simpa [normBlk] using this
  rw [← hA, Nat.add_assoc]; exact hE (k + i) x (by rw [h i hi]; exact hx)

variable {Q : Program} {A r : ℕ} (hN : Embeds Q (normBlk A r) A)

include hN

lemma nsub_gen : NSub Q A r := by
  intro s hpc hh hp0 hp1 hp2 hb0
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [run_exec_at (i := 0) hN rfl (by dsimp only; omega) rfl, cw_exec_at (i := 0) hN rfl (by dsimp only; omega) rfl]
  simp only [exec, coreExec, wcell, if_pos hb0, Option.toFinset_none, Finset.empty_union]
  rw [run_exec_at (i := 2) hN rfl rfl rfl, cw_exec_at (i := 2) hN rfl rfl rfl]
  simp only [exec, coreExec, wcell, Option.toFinset_none, Finset.empty_union]
  rw [run_exec_at (i := 3) hN rfl (by first | rfl | (dsimp only; omega)) rfl, cw_exec_at (i := 3) hN rfl (by first | rfl | (dsimp only; omega)) rfl]
  simp only [exec, coreExec, wcell, le_refl, if_true, Option.toFinset_none, Finset.empty_union]
  rw [run_zero, cw_zero]
  refine ⟨by simp [hpc], rfl, ?_, ?_, rfl, rfl, rfl, by ring, rfl⟩
  · simp
  · intro x hx; simp [hx]

lemma nab_gen : NAB Q A (A + 4) r := by
  intro s hpc hh hp0 hp1 hp2 hb0
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  have hn : ¬ ptrs 11 ≤ ptrs r := not_le.2 hb0
  rw [run_exec_at (i := 0) hN rfl (by dsimp only; omega) rfl, cw_exec_at (i := 0) hN rfl (by dsimp only; omega) rfl]
  simp only [exec, coreExec, wcell, if_neg hn, Option.toFinset_none, Finset.empty_union]
  rw [run_exec_at (i := 1) hN rfl (by dsimp only; omega) rfl, cw_exec_at (i := 1) hN rfl (by dsimp only; omega) rfl]
  simp only [exec, coreExec, wcell, le_refl, if_true, Option.toFinset_none, Finset.empty_union]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by ring, rfl⟩

lemma nadd_gen : NAdd Q (A + 4) r := by
  intro s hpc hh hp0 hp1 hp2 hb0
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  have hn : ¬ ptrs 0 ≤ ptrs r := by rw [hp0]; exact not_le.2 hb0
  rw [run_exec_at (i := 4) hN rfl (by dsimp only; omega) rfl, cw_exec_at (i := 4) hN rfl (by dsimp only; omega) rfl]
  simp only [exec, coreExec, wcell, if_neg hn, Option.toFinset_none, Finset.empty_union]
  rw [run_exec_at (i := 5) hN rfl (by dsimp only; omega) rfl, cw_exec_at (i := 5) hN rfl (by dsimp only; omega) rfl]
  simp only [exec, coreExec, wcell, Option.toFinset_none, Finset.empty_union]
  rw [run_exec_at (i := 6) hN rfl (by dsimp only; omega) rfl, cw_exec_at (i := 6) hN rfl (by dsimp only; omega) rfl]
  simp only [exec, coreExec, wcell, le_refl, if_true, Option.toFinset_none, Finset.empty_union]
  rw [run_zero, cw_zero]
  refine ⟨by simp [hpc], rfl, ?_, ?_, rfl, rfl, rfl, by ring, rfl⟩
  · simp
  · intro x hx; simp [hx]

lemma nout_gen (s : State) (hpc : s.core.pc = A + 4) (hh : s.halted = false) (hp0 : s.core.ptrs 0 = 0)
    (hb0 : 0 ≤ s.core.ptrs r) :
    (run Q s detTape 1).core.pc = A + 7 ∧ (run Q s detTape 1).halted = false ∧
      (run Q s detTape 1).core.ptrs = s.core.ptrs ∧ (run Q s detTape 1).core.regs = s.core.regs ∧
      (run Q s detTape 1).core.mem = s.core.mem ∧ (run Q s detTape 1).integerMemory = s.integerMemory ∧
      (run Q s detTape 1).work = s.work + 1 ∧ cellsWritten Q s 1 = ∅ := by
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hb0 ⊢
  subst hh
  have hy : ptrs 0 ≤ ptrs r := by rw [hp0]; exact hb0
  rw [run_exec_at (i := 4) hN rfl (by dsimp only; omega) rfl, cw_exec_at (i := 4) hN rfl (by dsimp only; omega) rfl]
  simp only [exec, coreExec, wcell, if_pos hy, Option.toFinset_none, Finset.empty_union]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DetANN.Thm11

-- ===== T11_PreSegA =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

lemma emb_n113 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 113 31) 113 :=
  emb_normBlk (k := 53) (emb_trans hE (emb_opre1 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n120 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 120 32) 120 :=
  emb_normBlk (k := 0) (emb_trans hE (emb_opre2 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n143 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 143 31) 143 :=
  emb_normBlk (k := 23) (emb_trans hE (emb_opre2 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n150 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 150 32) 150 :=
  emb_normBlk (k := 30) (emb_trans hE (emb_opre2 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n173 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 173 31) 173 :=
  emb_normBlk (k := 53) (emb_trans hE (emb_opre2 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n180 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 180 32) 180 :=
  emb_normBlk (k := 0) (emb_trans hE (emb_opre3 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n203 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 203 31) 203 :=
  emb_normBlk (k := 23) (emb_trans hE (emb_opre3 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n210 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 210 32) 210 :=
  emb_normBlk (k := 30) (emb_trans hE (emb_opre3 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n233 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 233 31) 233 :=
  emb_normBlk (k := 53) (emb_trans hE (emb_opre3 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n240 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 240 32) 240 :=
  emb_normBlk (k := 0) (emb_trans hE (emb_opre4 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n263 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 263 31) 263 :=
  emb_normBlk (k := 23) (emb_trans hE (emb_opre4 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n270 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 270 32) 270 :=
  emb_normBlk (k := 30) (emb_trans hE (emb_opre4 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n293 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 293 31) 293 :=
  emb_normBlk (k := 53) (emb_trans hE (emb_opre4 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n300 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 300 32) 300 :=
  emb_normBlk (k := 0) (emb_trans hE (emb_opre5 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n323 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 323 31) 323 :=
  emb_normBlk (k := 23) (emb_trans hE (emb_opre5 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

lemma emb_n330 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) :
    Embeds Q (normBlk 330 32) 330 :=
  emb_normBlk (k := 30) (emb_trans hE (emb_opre5 c0 Cb K Cp X3)) (by norm_num) (by intro i hi; interval_cases i <;> rfl)

/-- Vertex `v = (x m₂ + y) s + b`: its row pointer; doubled coordinates. -/
lemma vb_head (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 102) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 26 < s.core.ptrs 13) :
    (run Q s detTape 11).core.pc = 113 ∧
      (run Q s detTape 11).halted = false ∧
      (run Q s detTape 11).core.ptrs 20 = s.core.ptrs 22 + s.core.ptrs 23 ∧
      (run Q s detTape 11).core.ptrs 27 = 2 * s.core.ptrs 19 ∧
      (run Q s detTape 11).core.ptrs 28 = 2 * s.core.ptrs 25 ∧
      (run Q s detTape 11).core.ptrs 29 = 2 * s.core.ptrs 19 + 1 ∧
      (run Q s detTape 11).core.ptrs 30 = 2 * s.core.ptrs 25 + 1 ∧
      (run Q s detTape 11).core.ptrs 31 = s.core.ptrs 19 + 2 * s.core.ptrs 25 ∧
      (run Q s detTape 11).core.ptrs 32 = s.core.ptrs 25 ∧
      (∀ x, x ≠ 20 → x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → x ≠ 32 → (run Q s detTape 11).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 11).core.regs = s.core.regs ∧
      (run Q s detTape 11).core.mem = s.core.mem ∧
      (run Q s detTape 11).integerMemory (s.core.ptrs 22 + s.core.ptrs 23) = s.core.ptrs 24 ∧
      (∀ z, z ≠ s.core.ptrs 22 + s.core.ptrs 23 → (run Q s detTape 11).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 11).work = s.work + 11 ∧
      ∀ c ∈ cellsWritten Q s 11, c = (false, s.core.ptrs 22 + s.core.ptrs 23) := by
  have hS60 := emb_trans hE (emb_opre1 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 hb0 ⊢
  subst hh
  rw [hpc]
  rw [run_exec_at (i := 42) hS60 rfl rfl rfl, cw_exec_at (i := 42) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 43) hS60 rfl rfl rfl, cw_exec_at (i := 43) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 44) hS60 rfl rfl rfl, cw_exec_at (i := 44) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 45) hS60 rfl rfl rfl, cw_exec_at (i := 45) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 46) hS60 rfl rfl rfl, cw_exec_at (i := 46) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS60 rfl rfl rfl, cw_exec_at (i := 47) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 48) hS60 rfl rfl rfl, cw_exec_at (i := 48) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 49) hS60 rfl rfl rfl, cw_exec_at (i := 49) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 50) hS60 rfl rfl rfl, cw_exec_at (i := 50) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 51) hS60 rfl rfl rfl, cw_exec_at (i := 51) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 52) hS60 rfl rfl rfl, cw_exec_at (i := 52) hS60 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; subst hc; simp; try omega)⟩

/-- Reduce ptr 31 by `m₂`. -/
lemma n113_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 113) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 31) :
    (run Q s detTape 3).core.pc = 113 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n113 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n113_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 113) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 117 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n113 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 31 by `m₂`. -/
lemma n113_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 117) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < 0) :
    (run Q s detTape 3).core.pc = 117 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n113 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n113_out (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 117) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : 0 ≤ s.core.ptrs 31) :
    (run Q s detTape 1).core.pc = 120 ∧
      (run Q s detTape 1).halted = false ∧
      (run Q s detTape 1).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 1).core.regs = s.core.regs ∧
      (run Q s detTape 1).core.mem = s.core.mem ∧
      (run Q s detTape 1).integerMemory = s.integerMemory ∧
      (run Q s detTape 1).work = s.work + 1 ∧
      cellsWritten Q s 1 = ∅ :=
  nout_gen (emb_n113 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hb0

/-- Reduce ptr 32 by `m₂`. -/
lemma n120_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 120) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 32) :
    (run Q s detTape 3).core.pc = 120 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n120 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n120_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 120) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 124 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n120 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 32 by `m₂`. -/
lemma n120_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 124) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < 0) :
    (run Q s detTape 3).core.pc = 124 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n120 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Reduce ptr 31 by `m₂`. -/
lemma n143_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 143) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 31) :
    (run Q s detTape 3).core.pc = 143 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n143 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n143_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 143) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 147 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n143 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 31 by `m₂`. -/
lemma n143_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 147) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < 0) :
    (run Q s detTape 3).core.pc = 147 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n143 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n143_out (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 147) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : 0 ≤ s.core.ptrs 31) :
    (run Q s detTape 1).core.pc = 150 ∧
      (run Q s detTape 1).halted = false ∧
      (run Q s detTape 1).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 1).core.regs = s.core.regs ∧
      (run Q s detTape 1).core.mem = s.core.mem ∧
      (run Q s detTape 1).integerMemory = s.integerMemory ∧
      (run Q s detTape 1).work = s.work + 1 ∧
      cellsWritten Q s 1 = ∅ :=
  nout_gen (emb_n143 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hb0

/-- Reduce ptr 32 by `m₂`. -/
lemma n150_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 150) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 32) :
    (run Q s detTape 3).core.pc = 150 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n150 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n150_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 150) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 154 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n150 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 32 by `m₂`. -/
lemma n150_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 154) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < 0) :
    (run Q s detTape 3).core.pc = 154 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n150 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Reduce ptr 31 by `m₂`. -/
lemma n173_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 173) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 31) :
    (run Q s detTape 3).core.pc = 173 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n173 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n173_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 173) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 177 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n173 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 31 by `m₂`. -/
lemma n173_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 177) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < 0) :
    (run Q s detTape 3).core.pc = 177 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n173 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n173_out (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 177) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : 0 ≤ s.core.ptrs 31) :
    (run Q s detTape 1).core.pc = 180 ∧
      (run Q s detTape 1).halted = false ∧
      (run Q s detTape 1).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 1).core.regs = s.core.regs ∧
      (run Q s detTape 1).core.mem = s.core.mem ∧
      (run Q s detTape 1).integerMemory = s.integerMemory ∧
      (run Q s detTape 1).work = s.work + 1 ∧
      cellsWritten Q s 1 = ∅ :=
  nout_gen (emb_n173 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hb0

/-- Reduce ptr 32 by `m₂`. -/
lemma n180_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 180) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 32) :
    (run Q s detTape 3).core.pc = 180 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n180 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n180_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 180) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 184 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n180 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 32 by `m₂`. -/
lemma n180_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 184) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < 0) :
    (run Q s detTape 3).core.pc = 184 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n180 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Reduce ptr 31 by `m₂`. -/
lemma n203_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 203) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 31) :
    (run Q s detTape 3).core.pc = 203 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n203 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n203_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 203) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 207 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n203 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 31 by `m₂`. -/
lemma n203_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 207) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < 0) :
    (run Q s detTape 3).core.pc = 207 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n203 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n203_out (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 207) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : 0 ≤ s.core.ptrs 31) :
    (run Q s detTape 1).core.pc = 210 ∧
      (run Q s detTape 1).halted = false ∧
      (run Q s detTape 1).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 1).core.regs = s.core.regs ∧
      (run Q s detTape 1).core.mem = s.core.mem ∧
      (run Q s detTape 1).integerMemory = s.integerMemory ∧
      (run Q s detTape 1).work = s.work + 1 ∧
      cellsWritten Q s 1 = ∅ :=
  nout_gen (emb_n203 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hb0

/-- Reduce ptr 32 by `m₂`. -/
lemma n210_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 210) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 32) :
    (run Q s detTape 3).core.pc = 210 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n210 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n210_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 210) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 214 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n210 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 32 by `m₂`. -/
lemma n210_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 214) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < 0) :
    (run Q s detTape 3).core.pc = 214 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n210 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Reduce ptr 31 by `m₂`. -/
lemma n233_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 233) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 31) :
    (run Q s detTape 3).core.pc = 233 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n233 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n233_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 233) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 237 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n233 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 31 by `m₂`. -/
lemma n233_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 237) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < 0) :
    (run Q s detTape 3).core.pc = 237 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n233 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n233_out (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 237) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : 0 ≤ s.core.ptrs 31) :
    (run Q s detTape 1).core.pc = 240 ∧
      (run Q s detTape 1).halted = false ∧
      (run Q s detTape 1).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 1).core.regs = s.core.regs ∧
      (run Q s detTape 1).core.mem = s.core.mem ∧
      (run Q s detTape 1).integerMemory = s.integerMemory ∧
      (run Q s detTape 1).work = s.work + 1 ∧
      cellsWritten Q s 1 = ∅ :=
  nout_gen (emb_n233 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hb0

/-- Reduce ptr 32 by `m₂`. -/
lemma n240_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 240) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 32) :
    (run Q s detTape 3).core.pc = 240 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n240 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n240_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 240) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 244 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n240 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 32 by `m₂`. -/
lemma n240_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 244) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < 0) :
    (run Q s detTape 3).core.pc = 244 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n240 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Reduce ptr 31 by `m₂`. -/
lemma n263_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 263) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 31) :
    (run Q s detTape 3).core.pc = 263 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n263 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n263_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 263) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 267 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n263 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 31 by `m₂`. -/
lemma n263_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 267) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < 0) :
    (run Q s detTape 3).core.pc = 267 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n263 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n263_out (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 267) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : 0 ≤ s.core.ptrs 31) :
    (run Q s detTape 1).core.pc = 270 ∧
      (run Q s detTape 1).halted = false ∧
      (run Q s detTape 1).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 1).core.regs = s.core.regs ∧
      (run Q s detTape 1).core.mem = s.core.mem ∧
      (run Q s detTape 1).integerMemory = s.integerMemory ∧
      (run Q s detTape 1).work = s.work + 1 ∧
      cellsWritten Q s 1 = ∅ :=
  nout_gen (emb_n263 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hb0

/-- Reduce ptr 32 by `m₂`. -/
lemma n270_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 270) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 32) :
    (run Q s detTape 3).core.pc = 270 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n270 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n270_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 270) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 274 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n270 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 32 by `m₂`. -/
lemma n270_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 274) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < 0) :
    (run Q s detTape 3).core.pc = 274 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n270 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Reduce ptr 31 by `m₂`. -/
lemma n293_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 293) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 31) :
    (run Q s detTape 3).core.pc = 293 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n293 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n293_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 293) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 297 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n293 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 31 by `m₂`. -/
lemma n293_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 297) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < 0) :
    (run Q s detTape 3).core.pc = 297 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n293 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n293_out (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 297) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : 0 ≤ s.core.ptrs 31) :
    (run Q s detTape 1).core.pc = 300 ∧
      (run Q s detTape 1).halted = false ∧
      (run Q s detTape 1).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 1).core.regs = s.core.regs ∧
      (run Q s detTape 1).core.mem = s.core.mem ∧
      (run Q s detTape 1).integerMemory = s.integerMemory ∧
      (run Q s detTape 1).work = s.work + 1 ∧
      cellsWritten Q s 1 = ∅ :=
  nout_gen (emb_n293 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hb0

/-- Reduce ptr 32 by `m₂`. -/
lemma n300_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 300) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 32) :
    (run Q s detTape 3).core.pc = 300 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n300 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n300_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 300) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 304 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n300 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 32 by `m₂`. -/
lemma n300_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 304) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < 0) :
    (run Q s detTape 3).core.pc = 304 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n300 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Reduce ptr 31 by `m₂`. -/
lemma n323_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 323) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 31) :
    (run Q s detTape 3).core.pc = 323 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n323 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n323_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 323) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 327 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n323 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 31 by `m₂`. -/
lemma n323_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 327) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 31 < 0) :
    (run Q s detTape 3).core.pc = 327 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 31 = s.core.ptrs 31 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 31 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n323 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n323_out (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 327) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : 0 ≤ s.core.ptrs 31) :
    (run Q s detTape 1).core.pc = 330 ∧
      (run Q s detTape 1).halted = false ∧
      (run Q s detTape 1).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 1).core.regs = s.core.regs ∧
      (run Q s detTape 1).core.mem = s.core.mem ∧
      (run Q s detTape 1).integerMemory = s.integerMemory ∧
      (run Q s detTape 1).work = s.work + 1 ∧
      cellsWritten Q s 1 = ∅ :=
  nout_gen (emb_n323 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hb0

/-- Reduce ptr 32 by `m₂`. -/
lemma n330_sub (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 330) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 11 ≤ s.core.ptrs 32) :
    (run Q s detTape 3).core.pc = 330 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 - s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nsub_gen (emb_n330 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

lemma n330_ab (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 330) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < s.core.ptrs 11) :
    (run Q s detTape 2).core.pc = 334 ∧
      (run Q s detTape 2).halted = false ∧
      (run Q s detTape 2).core.ptrs = s.core.ptrs ∧
      (run Q s detTape 2).core.regs = s.core.regs ∧
      (run Q s detTape 2).core.mem = s.core.mem ∧
      (run Q s detTape 2).integerMemory = s.integerMemory ∧
      (run Q s detTape 2).work = s.work + 2 ∧
      cellsWritten Q s 2 = ∅ :=
  nab_gen (emb_n330 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Raise ptr 32 by `m₂`. -/
lemma n330_add (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (s : State)
    (hpc : s.core.pc = 334) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (hb0 : s.core.ptrs 32 < 0) :
    (run Q s detTape 3).core.pc = 334 ∧
      (run Q s detTape 3).halted = false ∧
      (run Q s detTape 3).core.ptrs 32 = s.core.ptrs 32 + s.core.ptrs 11 ∧
      (∀ x, x ≠ 32 → (run Q s detTape 3).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 3).core.regs = s.core.regs ∧
      (run Q s detTape 3).core.mem = s.core.mem ∧
      (run Q s detTape 3).integerMemory = s.integerMemory ∧
      (run Q s detTape 3).work = s.work + 3 ∧
      cellsWritten Q s 3 = ∅ :=
  nadd_gen (emb_n330 Q c0 Cb K Cp X3 hE) s hpc hh hp0 hp1 hp2 hb0

/-- Neighbour 0, `s = 2`: store `u` and `u + 1`. -/
lemma nb0_s2 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (xv yv : ℤ) (s : State)
    (hpc : s.core.pc = 124) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 17 + s.core.ptrs 31) = xv)
    (fi1 : s.integerMemory (s.core.ptrs 18 + s.core.ptrs 32) = yv)
    (hb0 : 0 ≤ s.core.ptrs 32)
    (hb1 : 1 < s.core.ptrs 13) :
    (run Q s detTape 17).core.pc = 143 ∧
      (run Q s detTape 17).halted = false ∧
      (run Q s detTape 17).core.ptrs 20 = s.core.ptrs 24 + 8 ∧
      (run Q s detTape 17).core.ptrs 31 = s.core.ptrs 19 - s.core.ptrs 28 ∧
      (run Q s detTape 17).core.ptrs 32 = s.core.ptrs 25 ∧
      (run Q s detTape 17).core.ptrs 33 = xv + yv ∧
      (run Q s detTape 17).core.ptrs 34 = xv + yv + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 31 → x ≠ 32 → x ≠ 33 → x ≠ 34 → (run Q s detTape 17).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 17).core.regs = s.core.regs ∧
      (run Q s detTape 17).core.mem = s.core.mem ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24) = xv + yv ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 8) = xv + yv + 1 ∧
      (∀ z, z ≠ s.core.ptrs 24 → z ≠ s.core.ptrs 24 + 8 → (run Q s detTape 17).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 17).work = s.work + 17 ∧
      ∀ c ∈ cellsWritten Q s 17, c = (false, s.core.ptrs 24) ∨ c = (false, s.core.ptrs 24 + 8) := by
  have hS120 := emb_trans hE (emb_opre2 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 fi1 hb0 hb1 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 17 + ptrs 31 → im z = xv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = ptrs 18 + ptrs 32 → im z = yv := fun z hz => hz ▸ fi1
  rw [hpc]
  rw [run_exec_at (i := 4) hS120 rfl rfl rfl, cw_exec_at (i := 4) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 7) hS120 rfl rfl rfl, cw_exec_at (i := 7) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS120 rfl rfl rfl, cw_exec_at (i := 8) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 9) hS120 rfl rfl rfl, cw_exec_at (i := 9) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 10) hS120 rfl rfl rfl, cw_exec_at (i := 10) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 11) hS120 rfl rfl rfl, cw_exec_at (i := 11) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 12) hS120 rfl rfl rfl, cw_exec_at (i := 12) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 13) hS120 rfl rfl rfl, cw_exec_at (i := 13) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 14) hS120 rfl rfl rfl, cw_exec_at (i := 14) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 15) hS120 rfl rfl rfl, cw_exec_at (i := 15) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 16) hS120 rfl rfl rfl, cw_exec_at (i := 16) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 17) hS120 rfl rfl rfl, cw_exec_at (i := 17) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 18) hS120 rfl rfl rfl, cw_exec_at (i := 18) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 19) hS120 rfl rfl rfl, cw_exec_at (i := 19) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS120 rfl rfl rfl, cw_exec_at (i := 20) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 21) hS120 rfl rfl rfl, cw_exec_at (i := 21) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 22) hS120 rfl rfl rfl, cw_exec_at (i := 22) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; rcases hc with h | h <;> subst h <;> simp <;> omega)⟩

/-- Neighbour 1, `s = 2`: store `u` and `u + 1`. -/
lemma nb1_s2 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (xv yv : ℤ) (s : State)
    (hpc : s.core.pc = 154) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 17 + s.core.ptrs 31) = xv)
    (fi1 : s.integerMemory (s.core.ptrs 18 + s.core.ptrs 32) = yv)
    (hb0 : 0 ≤ s.core.ptrs 32)
    (hb1 : 1 < s.core.ptrs 13) :
    (run Q s detTape 17).core.pc = 173 ∧
      (run Q s detTape 17).halted = false ∧
      (run Q s detTape 17).core.ptrs 20 = s.core.ptrs 24 + 9 ∧
      (run Q s detTape 17).core.ptrs 31 = s.core.ptrs 19 + s.core.ptrs 30 ∧
      (run Q s detTape 17).core.ptrs 32 = s.core.ptrs 25 ∧
      (run Q s detTape 17).core.ptrs 33 = xv + yv ∧
      (run Q s detTape 17).core.ptrs 34 = xv + yv + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 31 → x ≠ 32 → x ≠ 33 → x ≠ 34 → (run Q s detTape 17).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 17).core.regs = s.core.regs ∧
      (run Q s detTape 17).core.mem = s.core.mem ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 1) = xv + yv ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 9) = xv + yv + 1 ∧
      (∀ z, z ≠ s.core.ptrs 24 + 1 → z ≠ s.core.ptrs 24 + 9 → (run Q s detTape 17).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 17).work = s.work + 17 ∧
      ∀ c ∈ cellsWritten Q s 17, c = (false, s.core.ptrs 24 + 1) ∨ c = (false, s.core.ptrs 24 + 9) := by
  have hS120 := emb_trans hE (emb_opre2 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 fi1 hb0 hb1 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 17 + ptrs 31 → im z = xv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = ptrs 18 + ptrs 32 → im z = yv := fun z hz => hz ▸ fi1
  rw [hpc]
  rw [run_exec_at (i := 34) hS120 rfl rfl rfl, cw_exec_at (i := 34) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 37) hS120 rfl rfl rfl, cw_exec_at (i := 37) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 38) hS120 rfl rfl rfl, cw_exec_at (i := 38) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 39) hS120 rfl rfl rfl, cw_exec_at (i := 39) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 40) hS120 rfl rfl rfl, cw_exec_at (i := 40) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 41) hS120 rfl rfl rfl, cw_exec_at (i := 41) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 42) hS120 rfl rfl rfl, cw_exec_at (i := 42) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 43) hS120 rfl rfl rfl, cw_exec_at (i := 43) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 44) hS120 rfl rfl rfl, cw_exec_at (i := 44) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 45) hS120 rfl rfl rfl, cw_exec_at (i := 45) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 46) hS120 rfl rfl rfl, cw_exec_at (i := 46) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS120 rfl rfl rfl, cw_exec_at (i := 47) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 48) hS120 rfl rfl rfl, cw_exec_at (i := 48) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 49) hS120 rfl rfl rfl, cw_exec_at (i := 49) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 50) hS120 rfl rfl rfl, cw_exec_at (i := 50) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 51) hS120 rfl rfl rfl, cw_exec_at (i := 51) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 52) hS120 rfl rfl rfl, cw_exec_at (i := 52) hS120 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; rcases hc with h | h <;> subst h <;> simp <;> omega)⟩

/-- Neighbour 2, `s = 2`: store `u` and `u + 1`. -/
lemma nb2_s2 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (xv yv : ℤ) (s : State)
    (hpc : s.core.pc = 184) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 17 + s.core.ptrs 31) = xv)
    (fi1 : s.integerMemory (s.core.ptrs 18 + s.core.ptrs 32) = yv)
    (hb0 : 0 ≤ s.core.ptrs 32)
    (hb1 : 1 < s.core.ptrs 13) :
    (run Q s detTape 17).core.pc = 203 ∧
      (run Q s detTape 17).halted = false ∧
      (run Q s detTape 17).core.ptrs 20 = s.core.ptrs 24 + 10 ∧
      (run Q s detTape 17).core.ptrs 31 = s.core.ptrs 19 - s.core.ptrs 30 ∧
      (run Q s detTape 17).core.ptrs 32 = s.core.ptrs 25 ∧
      (run Q s detTape 17).core.ptrs 33 = xv + yv ∧
      (run Q s detTape 17).core.ptrs 34 = xv + yv + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 31 → x ≠ 32 → x ≠ 33 → x ≠ 34 → (run Q s detTape 17).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 17).core.regs = s.core.regs ∧
      (run Q s detTape 17).core.mem = s.core.mem ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 2) = xv + yv ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 10) = xv + yv + 1 ∧
      (∀ z, z ≠ s.core.ptrs 24 + 2 → z ≠ s.core.ptrs 24 + 10 → (run Q s detTape 17).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 17).work = s.work + 17 ∧
      ∀ c ∈ cellsWritten Q s 17, c = (false, s.core.ptrs 24 + 2) ∨ c = (false, s.core.ptrs 24 + 10) := by
  have hS180 := emb_trans hE (emb_opre3 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 fi1 hb0 hb1 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 17 + ptrs 31 → im z = xv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = ptrs 18 + ptrs 32 → im z = yv := fun z hz => hz ▸ fi1
  rw [hpc]
  rw [run_exec_at (i := 4) hS180 rfl rfl rfl, cw_exec_at (i := 4) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 7) hS180 rfl rfl rfl, cw_exec_at (i := 7) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS180 rfl rfl rfl, cw_exec_at (i := 8) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 9) hS180 rfl rfl rfl, cw_exec_at (i := 9) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 10) hS180 rfl rfl rfl, cw_exec_at (i := 10) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 11) hS180 rfl rfl rfl, cw_exec_at (i := 11) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 12) hS180 rfl rfl rfl, cw_exec_at (i := 12) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 13) hS180 rfl rfl rfl, cw_exec_at (i := 13) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 14) hS180 rfl rfl rfl, cw_exec_at (i := 14) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 15) hS180 rfl rfl rfl, cw_exec_at (i := 15) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 16) hS180 rfl rfl rfl, cw_exec_at (i := 16) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 17) hS180 rfl rfl rfl, cw_exec_at (i := 17) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 18) hS180 rfl rfl rfl, cw_exec_at (i := 18) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 19) hS180 rfl rfl rfl, cw_exec_at (i := 19) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS180 rfl rfl rfl, cw_exec_at (i := 20) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 21) hS180 rfl rfl rfl, cw_exec_at (i := 21) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 22) hS180 rfl rfl rfl, cw_exec_at (i := 22) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; rcases hc with h | h <;> subst h <;> simp <;> omega)⟩

/-- Neighbour 3, `s = 2`: store `u` and `u + 1`. -/
lemma nb3_s2 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (xv yv : ℤ) (s : State)
    (hpc : s.core.pc = 214) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 17 + s.core.ptrs 31) = xv)
    (fi1 : s.integerMemory (s.core.ptrs 18 + s.core.ptrs 32) = yv)
    (hb0 : 0 ≤ s.core.ptrs 32)
    (hb1 : 1 < s.core.ptrs 13) :
    (run Q s detTape 17).core.pc = 233 ∧
      (run Q s detTape 17).halted = false ∧
      (run Q s detTape 17).core.ptrs 20 = s.core.ptrs 24 + 11 ∧
      (run Q s detTape 17).core.ptrs 31 = s.core.ptrs 19 ∧
      (run Q s detTape 17).core.ptrs 32 = s.core.ptrs 25 + s.core.ptrs 27 ∧
      (run Q s detTape 17).core.ptrs 33 = xv + yv ∧
      (run Q s detTape 17).core.ptrs 34 = xv + yv + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 31 → x ≠ 32 → x ≠ 33 → x ≠ 34 → (run Q s detTape 17).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 17).core.regs = s.core.regs ∧
      (run Q s detTape 17).core.mem = s.core.mem ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 3) = xv + yv ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 11) = xv + yv + 1 ∧
      (∀ z, z ≠ s.core.ptrs 24 + 3 → z ≠ s.core.ptrs 24 + 11 → (run Q s detTape 17).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 17).work = s.work + 17 ∧
      ∀ c ∈ cellsWritten Q s 17, c = (false, s.core.ptrs 24 + 3) ∨ c = (false, s.core.ptrs 24 + 11) := by
  have hS180 := emb_trans hE (emb_opre3 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 fi1 hb0 hb1 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 17 + ptrs 31 → im z = xv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = ptrs 18 + ptrs 32 → im z = yv := fun z hz => hz ▸ fi1
  rw [hpc]
  rw [run_exec_at (i := 34) hS180 rfl rfl rfl, cw_exec_at (i := 34) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 37) hS180 rfl rfl rfl, cw_exec_at (i := 37) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 38) hS180 rfl rfl rfl, cw_exec_at (i := 38) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 39) hS180 rfl rfl rfl, cw_exec_at (i := 39) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 40) hS180 rfl rfl rfl, cw_exec_at (i := 40) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 41) hS180 rfl rfl rfl, cw_exec_at (i := 41) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 42) hS180 rfl rfl rfl, cw_exec_at (i := 42) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 43) hS180 rfl rfl rfl, cw_exec_at (i := 43) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 44) hS180 rfl rfl rfl, cw_exec_at (i := 44) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 45) hS180 rfl rfl rfl, cw_exec_at (i := 45) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 46) hS180 rfl rfl rfl, cw_exec_at (i := 46) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS180 rfl rfl rfl, cw_exec_at (i := 47) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 48) hS180 rfl rfl rfl, cw_exec_at (i := 48) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 49) hS180 rfl rfl rfl, cw_exec_at (i := 49) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 50) hS180 rfl rfl rfl, cw_exec_at (i := 50) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 51) hS180 rfl rfl rfl, cw_exec_at (i := 51) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 52) hS180 rfl rfl rfl, cw_exec_at (i := 52) hS180 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; rcases hc with h | h <;> subst h <;> simp <;> omega)⟩

/-- Neighbour 4, `s = 2`: store `u` and `u + 1`. -/
lemma nb4_s2 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (xv yv : ℤ) (s : State)
    (hpc : s.core.pc = 244) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 17 + s.core.ptrs 31) = xv)
    (fi1 : s.integerMemory (s.core.ptrs 18 + s.core.ptrs 32) = yv)
    (hb0 : 0 ≤ s.core.ptrs 32)
    (hb1 : 1 < s.core.ptrs 13) :
    (run Q s detTape 17).core.pc = 263 ∧
      (run Q s detTape 17).halted = false ∧
      (run Q s detTape 17).core.ptrs 20 = s.core.ptrs 24 + 12 ∧
      (run Q s detTape 17).core.ptrs 31 = s.core.ptrs 19 ∧
      (run Q s detTape 17).core.ptrs 32 = s.core.ptrs 25 - s.core.ptrs 27 ∧
      (run Q s detTape 17).core.ptrs 33 = xv + yv ∧
      (run Q s detTape 17).core.ptrs 34 = xv + yv + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 31 → x ≠ 32 → x ≠ 33 → x ≠ 34 → (run Q s detTape 17).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 17).core.regs = s.core.regs ∧
      (run Q s detTape 17).core.mem = s.core.mem ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 4) = xv + yv ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 12) = xv + yv + 1 ∧
      (∀ z, z ≠ s.core.ptrs 24 + 4 → z ≠ s.core.ptrs 24 + 12 → (run Q s detTape 17).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 17).work = s.work + 17 ∧
      ∀ c ∈ cellsWritten Q s 17, c = (false, s.core.ptrs 24 + 4) ∨ c = (false, s.core.ptrs 24 + 12) := by
  have hS240 := emb_trans hE (emb_opre4 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 fi1 hb0 hb1 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 17 + ptrs 31 → im z = xv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = ptrs 18 + ptrs 32 → im z = yv := fun z hz => hz ▸ fi1
  rw [hpc]
  rw [run_exec_at (i := 4) hS240 rfl rfl rfl, cw_exec_at (i := 4) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 7) hS240 rfl rfl rfl, cw_exec_at (i := 7) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS240 rfl rfl rfl, cw_exec_at (i := 8) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 9) hS240 rfl rfl rfl, cw_exec_at (i := 9) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 10) hS240 rfl rfl rfl, cw_exec_at (i := 10) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 11) hS240 rfl rfl rfl, cw_exec_at (i := 11) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 12) hS240 rfl rfl rfl, cw_exec_at (i := 12) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 13) hS240 rfl rfl rfl, cw_exec_at (i := 13) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 14) hS240 rfl rfl rfl, cw_exec_at (i := 14) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 15) hS240 rfl rfl rfl, cw_exec_at (i := 15) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 16) hS240 rfl rfl rfl, cw_exec_at (i := 16) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 17) hS240 rfl rfl rfl, cw_exec_at (i := 17) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 18) hS240 rfl rfl rfl, cw_exec_at (i := 18) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 19) hS240 rfl rfl rfl, cw_exec_at (i := 19) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS240 rfl rfl rfl, cw_exec_at (i := 20) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 21) hS240 rfl rfl rfl, cw_exec_at (i := 21) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 22) hS240 rfl rfl rfl, cw_exec_at (i := 22) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; rcases hc with h | h <;> subst h <;> simp <;> omega)⟩

/-- Neighbour 5, `s = 2`: store `u` and `u + 1`. -/
lemma nb5_s2 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (xv yv : ℤ) (s : State)
    (hpc : s.core.pc = 274) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 17 + s.core.ptrs 31) = xv)
    (fi1 : s.integerMemory (s.core.ptrs 18 + s.core.ptrs 32) = yv)
    (hb0 : 0 ≤ s.core.ptrs 32)
    (hb1 : 1 < s.core.ptrs 13) :
    (run Q s detTape 17).core.pc = 293 ∧
      (run Q s detTape 17).halted = false ∧
      (run Q s detTape 17).core.ptrs 20 = s.core.ptrs 24 + 13 ∧
      (run Q s detTape 17).core.ptrs 31 = s.core.ptrs 19 ∧
      (run Q s detTape 17).core.ptrs 32 = s.core.ptrs 25 + s.core.ptrs 29 ∧
      (run Q s detTape 17).core.ptrs 33 = xv + yv ∧
      (run Q s detTape 17).core.ptrs 34 = xv + yv + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 31 → x ≠ 32 → x ≠ 33 → x ≠ 34 → (run Q s detTape 17).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 17).core.regs = s.core.regs ∧
      (run Q s detTape 17).core.mem = s.core.mem ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 5) = xv + yv ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 13) = xv + yv + 1 ∧
      (∀ z, z ≠ s.core.ptrs 24 + 5 → z ≠ s.core.ptrs 24 + 13 → (run Q s detTape 17).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 17).work = s.work + 17 ∧
      ∀ c ∈ cellsWritten Q s 17, c = (false, s.core.ptrs 24 + 5) ∨ c = (false, s.core.ptrs 24 + 13) := by
  have hS240 := emb_trans hE (emb_opre4 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 fi1 hb0 hb1 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 17 + ptrs 31 → im z = xv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = ptrs 18 + ptrs 32 → im z = yv := fun z hz => hz ▸ fi1
  rw [hpc]
  rw [run_exec_at (i := 34) hS240 rfl rfl rfl, cw_exec_at (i := 34) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 37) hS240 rfl rfl rfl, cw_exec_at (i := 37) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 38) hS240 rfl rfl rfl, cw_exec_at (i := 38) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 39) hS240 rfl rfl rfl, cw_exec_at (i := 39) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 40) hS240 rfl rfl rfl, cw_exec_at (i := 40) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 41) hS240 rfl rfl rfl, cw_exec_at (i := 41) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 42) hS240 rfl rfl rfl, cw_exec_at (i := 42) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 43) hS240 rfl rfl rfl, cw_exec_at (i := 43) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 44) hS240 rfl rfl rfl, cw_exec_at (i := 44) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 45) hS240 rfl rfl rfl, cw_exec_at (i := 45) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 46) hS240 rfl rfl rfl, cw_exec_at (i := 46) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS240 rfl rfl rfl, cw_exec_at (i := 47) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 48) hS240 rfl rfl rfl, cw_exec_at (i := 48) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 49) hS240 rfl rfl rfl, cw_exec_at (i := 49) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 50) hS240 rfl rfl rfl, cw_exec_at (i := 50) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 51) hS240 rfl rfl rfl, cw_exec_at (i := 51) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 52) hS240 rfl rfl rfl, cw_exec_at (i := 52) hS240 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; rcases hc with h | h <;> subst h <;> simp <;> omega)⟩

/-- Neighbour 6, `s = 2`: store `u` and `u + 1`. -/
lemma nb6_s2 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (xv yv : ℤ) (s : State)
    (hpc : s.core.pc = 304) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 17 + s.core.ptrs 31) = xv)
    (fi1 : s.integerMemory (s.core.ptrs 18 + s.core.ptrs 32) = yv)
    (hb0 : 0 ≤ s.core.ptrs 32)
    (hb1 : 1 < s.core.ptrs 13) :
    (run Q s detTape 17).core.pc = 323 ∧
      (run Q s detTape 17).halted = false ∧
      (run Q s detTape 17).core.ptrs 20 = s.core.ptrs 24 + 14 ∧
      (run Q s detTape 17).core.ptrs 31 = s.core.ptrs 19 ∧
      (run Q s detTape 17).core.ptrs 32 = s.core.ptrs 25 - s.core.ptrs 29 ∧
      (run Q s detTape 17).core.ptrs 33 = xv + yv ∧
      (run Q s detTape 17).core.ptrs 34 = xv + yv + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 31 → x ≠ 32 → x ≠ 33 → x ≠ 34 → (run Q s detTape 17).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 17).core.regs = s.core.regs ∧
      (run Q s detTape 17).core.mem = s.core.mem ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 6) = xv + yv ∧
      (run Q s detTape 17).integerMemory (s.core.ptrs 24 + 14) = xv + yv + 1 ∧
      (∀ z, z ≠ s.core.ptrs 24 + 6 → z ≠ s.core.ptrs 24 + 14 → (run Q s detTape 17).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 17).work = s.work + 17 ∧
      ∀ c ∈ cellsWritten Q s 17, c = (false, s.core.ptrs 24 + 6) ∨ c = (false, s.core.ptrs 24 + 14) := by
  have hS300 := emb_trans hE (emb_opre5 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 fi1 hb0 hb1 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 17 + ptrs 31 → im z = xv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = ptrs 18 + ptrs 32 → im z = yv := fun z hz => hz ▸ fi1
  rw [hpc]
  rw [run_exec_at (i := 4) hS300 rfl rfl rfl, cw_exec_at (i := 4) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 7) hS300 rfl rfl rfl, cw_exec_at (i := 7) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 8) hS300 rfl rfl rfl, cw_exec_at (i := 8) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 9) hS300 rfl rfl rfl, cw_exec_at (i := 9) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 10) hS300 rfl rfl rfl, cw_exec_at (i := 10) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 11) hS300 rfl rfl rfl, cw_exec_at (i := 11) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 12) hS300 rfl rfl rfl, cw_exec_at (i := 12) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 13) hS300 rfl rfl rfl, cw_exec_at (i := 13) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 14) hS300 rfl rfl rfl, cw_exec_at (i := 14) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 15) hS300 rfl rfl rfl, cw_exec_at (i := 15) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 16) hS300 rfl rfl rfl, cw_exec_at (i := 16) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 17) hS300 rfl rfl rfl, cw_exec_at (i := 17) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 18) hS300 rfl rfl rfl, cw_exec_at (i := 18) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 19) hS300 rfl rfl rfl, cw_exec_at (i := 19) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 20) hS300 rfl rfl rfl, cw_exec_at (i := 20) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 21) hS300 rfl rfl rfl, cw_exec_at (i := 21) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 22) hS300 rfl rfl rfl, cw_exec_at (i := 22) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; rcases hc with h | h <;> subst h <;> simp <;> omega)⟩

/-- Neighbour 7, `s = 2`: store `u` and `u + 1`. -/
lemma nb7_s2 (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0) (xv yv : ℤ) (s : State)
    (hpc : s.core.pc = 334) (hh : s.halted = false)
    (hp0 : s.core.ptrs 0 = 0)
    (hp1 : s.core.ptrs 1 = 1)
    (hp2 : s.core.ptrs 2 = 2)
    (fi0 : s.integerMemory (s.core.ptrs 17 + s.core.ptrs 31) = xv)
    (fi1 : s.integerMemory (s.core.ptrs 18 + s.core.ptrs 32) = yv)
    (hb0 : 0 ≤ s.core.ptrs 32)
    (hb1 : 1 < s.core.ptrs 13) :
    (run Q s detTape 20).core.pc = 102 ∧
      (run Q s detTape 20).halted = false ∧
      (run Q s detTape 20).core.ptrs 20 = 16 ∧
      (run Q s detTape 20).core.ptrs 23 = s.core.ptrs 23 + 1 ∧
      (run Q s detTape 20).core.ptrs 24 = s.core.ptrs 24 + 16 ∧
      (run Q s detTape 20).core.ptrs 26 = s.core.ptrs 26 + 1 ∧
      (run Q s detTape 20).core.ptrs 33 = xv + yv ∧
      (run Q s detTape 20).core.ptrs 34 = xv + yv + 1 ∧
      (∀ x, x ≠ 20 → x ≠ 23 → x ≠ 24 → x ≠ 26 → x ≠ 33 → x ≠ 34 → (run Q s detTape 20).core.ptrs x = s.core.ptrs x) ∧
      (run Q s detTape 20).core.regs = s.core.regs ∧
      (run Q s detTape 20).core.mem = s.core.mem ∧
      (run Q s detTape 20).integerMemory (s.core.ptrs 24 + 7) = xv + yv ∧
      (run Q s detTape 20).integerMemory (s.core.ptrs 24 + 15) = xv + yv + 1 ∧
      (∀ z, z ≠ s.core.ptrs 24 + 7 → z ≠ s.core.ptrs 24 + 15 → (run Q s detTape 20).integerMemory z = s.integerMemory z) ∧
      (run Q s detTape 20).work = s.work + 20 ∧
      ∀ c ∈ cellsWritten Q s 20, c = (false, s.core.ptrs 24 + 7) ∨ c = (false, s.core.ptrs 24 + 15) := by
  have hS300 := emb_trans hE (emb_opre5 c0 Cb K Cp X3)
  obtain ⟨⟨pc, regs, ptrs, mem⟩, im, cur, hlt, w⟩ := s
  simp only at hpc hh hp0 hp1 hp2 fi0 fi1 hb0 hb1 ⊢
  subst hh
  have ei0 : ∀ z, z = ptrs 17 + ptrs 31 → im z = xv := fun z hz => hz ▸ fi0
  have ei1 : ∀ z, z = ptrs 18 + ptrs 32 → im z = yv := fun z hz => hz ▸ fi1
  rw [hpc]
  rw [run_exec_at (i := 34) hS300 rfl rfl rfl, cw_exec_at (i := 34) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 37) hS300 rfl rfl rfl, cw_exec_at (i := 37) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 38) hS300 rfl rfl rfl, cw_exec_at (i := 38) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 39) hS300 rfl rfl rfl, cw_exec_at (i := 39) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 40) hS300 rfl rfl rfl, cw_exec_at (i := 40) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  simp (disch := omega) only [ei0, ei1]
  rw [run_exec_at (i := 41) hS300 rfl rfl rfl, cw_exec_at (i := 41) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 42) hS300 rfl rfl rfl, cw_exec_at (i := 42) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 43) hS300 rfl rfl rfl, cw_exec_at (i := 43) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 44) hS300 rfl rfl rfl, cw_exec_at (i := 44) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 45) hS300 rfl rfl rfl, cw_exec_at (i := 45) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 46) hS300 rfl rfl rfl, cw_exec_at (i := 46) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 47) hS300 rfl rfl rfl, cw_exec_at (i := 47) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 48) hS300 rfl rfl rfl, cw_exec_at (i := 48) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 49) hS300 rfl rfl rfl, cw_exec_at (i := 49) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 50) hS300 rfl rfl rfl, cw_exec_at (i := 50) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 51) hS300 rfl rfl rfl, cw_exec_at (i := 51) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 52) hS300 rfl rfl rfl, cw_exec_at (i := 52) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 53) hS300 rfl rfl rfl, cw_exec_at (i := 53) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 54) hS300 rfl rfl rfl, cw_exec_at (i := 54) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_exec_at (i := 55) hS300 rfl rfl rfl, cw_exec_at (i := 55) hS300 rfl rfl rfl]; simp (config := {decide := true}) only [exec, coreExec, wcell, Nat.add_assoc, Nat.reduceAdd, Function.update_apply, if_true, if_false, le_refl]; try simp (disch := first | assumption | omega) only [if_pos, if_neg]
  rw [run_zero, cw_zero]
  exact ⟨rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro x _ _ _ _ _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, rfl, (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by (simp (disch := omega) only [Function.update_apply, if_pos, if_neg, if_true, if_false]; try ring_nf; try omega)), (by intro z _ _; simp (disch := omega) only [Function.update_apply, if_pos, if_neg]), rfl, (by intro c hc; simp only [Option.toFinset_none, Option.toFinset_some, Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hc; rcases hc with h | h <;> subst h <;> simp <;> omega)⟩

end DetANN.Thm11

-- ===== T11_PreA3 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

/-- The pointers that stay fixed during the body of one vertex. -/
def VFix (s : State) (M : ℕ) (sv : ℤ) (XB p : ℤ) (x y : ℕ) : Prop :=
  s.core.ptrs 0 = 0 ∧ s.core.ptrs 1 = 1 ∧ s.core.ptrs 2 = 2 ∧ s.core.ptrs 11 = M ∧ s.core.ptrs 13 = sv ∧
    s.core.ptrs 17 = XB ∧ s.core.ptrs 18 = XB + M ∧ s.core.ptrs 19 = x ∧ s.core.ptrs 24 = p ∧
    s.core.ptrs 25 = y ∧ s.core.ptrs 27 = 2 * x ∧ s.core.ptrs 28 = 2 * y ∧ s.core.ptrs 29 = 2 * x + 1 ∧
    s.core.ptrs 30 = 2 * y + 1

lemma vfix_frame {s s' : State} {M : ℕ} {sv XB p : ℤ} {x y : ℕ} {Wm Wi : ℤ → Prop} (h : VFix s M sv XB p x y)
    (hF : F11 {20, 31, 32, 33, 34} ∅ Wm Wi s s') : VFix s' M sv XB p x y := by
  obtain ⟨k0, k1, k2, k11, k13, k17, k18, k19, k24, k25, k27, k28, k29, k30⟩ := h
  exact ⟨(hF.1 0 (by decide)).trans k0, (hF.1 1 (by decide)).trans k1, (hF.1 2 (by decide)).trans k2,
    (hF.1 11 (by decide)).trans k11, (hF.1 13 (by decide)).trans k13, (hF.1 17 (by decide)).trans k17,
    (hF.1 18 (by decide)).trans k18, (hF.1 19 (by decide)).trans k19, (hF.1 24 (by decide)).trans k24,
    (hF.1 25 (by decide)).trans k25, (hF.1 27 (by decide)).trans k27, (hF.1 28 (by decide)).trans k28,
    (hF.1 29 (by decide)).trans k29, (hF.1 30 (by decide)).trans k30⟩

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- Neighbour block 0 (`s = 2`): reduce `nx`, `ny` mod `m₂`, store the two occurrences. -/
lemma nbblk_0_2 (M : ℕ) (XB p : ℤ) (x y : ℕ) (s : State) (hpc : s.core.pc = 113) (hh : s.halted = false)
    (hV : VFix s M 2 XB p x y) (hT : VTab s M 2 XB) (hx : x < M) (hy : y < M)
    (cx : s.core.ptrs 31 = (x : ℤ) + 2 * (y : ℤ)) (cy : s.core.ptrs 32 = (y : ℤ)) :
    ∃ u, u ≤ 51 ∧ (run Q s detTape u).core.pc = 143 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 31 = (x : ℤ) - 2 * (y : ℤ) ∧
      (run Q s detTape u).core.ptrs 32 = (y : ℤ) ∧
      (run Q s detTape u).integerMemory (p) = nbEnc M 2 x y 0 ∧
      (run Q s detTape u).integerMemory (p + 8) = nbEnc M 2 x y 0 + (2 - 1) ∧
      F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun z => z = p ∨ z = p + 8) s (run Q s detTape u) := by
  obtain ⟨k0, k1, k2, k11, k13, k17, k18, -, k24, -, -, -, -, -⟩ := id hV
  have hM : (0 : ℤ) < M := by omega
  obtain ⟨u1, hu1, r1, r2, r3, r4, rF⟩ := norm_AB (r := 31) (by decide) (by decide) (by decide) (by decide)
    (n113_sub Q c0 Cb K Cp X3 hE) (n113_ab Q c0 Cb K Cp X3 hE) (n113_add Q c0 Cb K Cp X3 hE)
    M ((x : ℤ) + 2 * (y : ℤ)) hM (by omega) (by omega) s hpc hh k0 k1 k2 k11 cx
  set e1 := run Q s detTape u1 with he1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, _⟩ := n113_out Q c0 Cb K Cp X3 hE e1 r1 r2
    ((rF.1 0 (by decide)).trans k0) ((rF.1 1 (by decide)).trans k1) ((rF.1 2 (by decide)).trans k2)
    (by rw [r4]; exact Int.emod_nonneg _ hM.ne')
  set e2 := run Q e1 detTape 1 with he2
  have F1 : F11 {31} ∅ (fun _ => False) (fun _ => False) s e2 :=
    f11_trans rF ⟨fun y' _ => by rw [o3], fun y' _ => by rw [o4], fun z _ => by rw [o5], fun z _ => by rw [o6]⟩
  obtain ⟨u3, hu3, s1, s2, s3, s4, sF⟩ := norm_AB (r := 32) (by decide) (by decide) (by decide) (by decide)
    (n120_sub Q c0 Cb K Cp X3 hE) (n120_ab Q c0 Cb K Cp X3 hE) (n120_add Q c0 Cb K Cp X3 hE)
    M ((y : ℤ)) hM (by omega) (by omega) e2 o1 o2 ((F1.1 0 (by decide)).trans k0) ((F1.1 1 (by decide)).trans k1)
    ((F1.1 2 (by decide)).trans k2) ((F1.1 11 (by decide)).trans k11) ((F1.1 32 (by decide)).trans cy)
  set e3 := run Q e2 detTape u3 with he3
  have F2 : F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun _ => False) s e3 :=
    f11_trans (f11_mono F1 (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
      (f11_mono sF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
  have x31 : e3.core.ptrs 31 = ((x : ℤ) + 2 * (y : ℤ)) % M := by rw [sF.1 31 (by decide), o3, r4]
  have xlt : (((x : ℤ) + 2 * (y : ℤ)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((x : ℤ) + 2 * (y : ℤ)) hM; have := Int.emod_nonneg ((x : ℤ) + 2 * (y : ℤ)) hM.ne'; omega
  have ylt : (((y : ℤ)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((y : ℤ)) hM; have := Int.emod_nonneg ((y : ℤ)) hM.ne'; omega
  have I3 : ∀ z, e3.integerMemory z = s.integerMemory z := fun z => F2.2.2.2 z id
  have k24' : e3.core.ptrs 24 = p := (F2.1 24 (by decide)).trans k24
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, _⟩ :=
    nb0_s2 Q c0 Cb K Cp X3 hE ((((x : ℤ) + 2 * (y : ℤ)) % M) * M * 2) ((((y : ℤ)) % M) * 2) e3 s1 s2
    ((F2.1 0 (by decide)).trans k0) ((F2.1 1 (by decide)).trans k1) ((F2.1 2 (by decide)).trans k2)
    (by rw [(F2.1 17 (by decide)).trans k17, x31, I3]
        have := (hT _ xlt).1; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [(F2.1 18 (by decide)).trans k18, s4, I3]
        have := (hT _ ylt).2; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [s4]; exact Int.emod_nonneg _ hM.ne')
    (by rw [(F2.1 13 (by decide)).trans k13] <;> norm_num)
  refine ⟨u1 + 1 + u3 + 17, by omega, ?_⟩
  rw [show u1 + 1 + u3 + 17 = u1 + 1 + u3 + 17 from rfl, run_add, run_add, run_add, ← he1, ← he2, ← he3]
  refine ⟨w1, w2, by rw [w14, s3, o7, r3]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w4]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [w5]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [show (p : ℤ) = e3.core.ptrs 24 by rw [k24'], w11]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · rw [show (p + 8 : ℤ) = e3.core.ptrs 24 + 8 by rw [k24'], w12]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · refine f11_trans (f11_mono F2 (by decide) (subset_refl _) (fun _ h => h.elim) (fun _ h => h.elim))
      ⟨fun y' hy' => w8 y' (by rintro rfl; simp at hy') (by rintro rfl; simp at hy') (by rintro rfl; simp at hy')
      (by rintro rfl; simp at hy') (by rintro rfl; simp at hy'),
      fun y' _ => by rw [w9], fun z _ => by rw [w10],
      fun z hz => w13 z (by rw [k24']; intro h; exact hz (Or.inl h))
        (by rw [k24']; intro h; exact hz (Or.inr h))⟩

/-- Neighbour block 1 (`s = 2`): reduce `nx`, `ny` mod `m₂`, store the two occurrences. -/
lemma nbblk_1_2 (M : ℕ) (XB p : ℤ) (x y : ℕ) (s : State) (hpc : s.core.pc = 143) (hh : s.halted = false)
    (hV : VFix s M 2 XB p x y) (hT : VTab s M 2 XB) (hx : x < M) (hy : y < M)
    (cx : s.core.ptrs 31 = (x : ℤ) - 2 * (y : ℤ)) (cy : s.core.ptrs 32 = (y : ℤ)) :
    ∃ u, u ≤ 51 ∧ (run Q s detTape u).core.pc = 173 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 31 = (x : ℤ) + (2 * (y : ℤ) + 1) ∧
      (run Q s detTape u).core.ptrs 32 = (y : ℤ) ∧
      (run Q s detTape u).integerMemory (p + 1) = nbEnc M 2 x y 1 ∧
      (run Q s detTape u).integerMemory (p + 9) = nbEnc M 2 x y 1 + (2 - 1) ∧
      F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun z => z = p + 1 ∨ z = p + 9) s (run Q s detTape u) := by
  obtain ⟨k0, k1, k2, k11, k13, k17, k18, -, k24, -, -, -, -, -⟩ := id hV
  have hM : (0 : ℤ) < M := by omega
  obtain ⟨u1, hu1, r1, r2, r3, r4, rF⟩ := norm_AB (r := 31) (by decide) (by decide) (by decide) (by decide)
    (n143_sub Q c0 Cb K Cp X3 hE) (n143_ab Q c0 Cb K Cp X3 hE) (n143_add Q c0 Cb K Cp X3 hE)
    M ((x : ℤ) - 2 * (y : ℤ)) hM (by omega) (by omega) s hpc hh k0 k1 k2 k11 cx
  set e1 := run Q s detTape u1 with he1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, _⟩ := n143_out Q c0 Cb K Cp X3 hE e1 r1 r2
    ((rF.1 0 (by decide)).trans k0) ((rF.1 1 (by decide)).trans k1) ((rF.1 2 (by decide)).trans k2)
    (by rw [r4]; exact Int.emod_nonneg _ hM.ne')
  set e2 := run Q e1 detTape 1 with he2
  have F1 : F11 {31} ∅ (fun _ => False) (fun _ => False) s e2 :=
    f11_trans rF ⟨fun y' _ => by rw [o3], fun y' _ => by rw [o4], fun z _ => by rw [o5], fun z _ => by rw [o6]⟩
  obtain ⟨u3, hu3, s1, s2, s3, s4, sF⟩ := norm_AB (r := 32) (by decide) (by decide) (by decide) (by decide)
    (n150_sub Q c0 Cb K Cp X3 hE) (n150_ab Q c0 Cb K Cp X3 hE) (n150_add Q c0 Cb K Cp X3 hE)
    M ((y : ℤ)) hM (by omega) (by omega) e2 o1 o2 ((F1.1 0 (by decide)).trans k0) ((F1.1 1 (by decide)).trans k1)
    ((F1.1 2 (by decide)).trans k2) ((F1.1 11 (by decide)).trans k11) ((F1.1 32 (by decide)).trans cy)
  set e3 := run Q e2 detTape u3 with he3
  have F2 : F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun _ => False) s e3 :=
    f11_trans (f11_mono F1 (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
      (f11_mono sF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
  have x31 : e3.core.ptrs 31 = ((x : ℤ) - 2 * (y : ℤ)) % M := by rw [sF.1 31 (by decide), o3, r4]
  have xlt : (((x : ℤ) - 2 * (y : ℤ)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((x : ℤ) - 2 * (y : ℤ)) hM; have := Int.emod_nonneg ((x : ℤ) - 2 * (y : ℤ)) hM.ne'; omega
  have ylt : (((y : ℤ)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((y : ℤ)) hM; have := Int.emod_nonneg ((y : ℤ)) hM.ne'; omega
  have I3 : ∀ z, e3.integerMemory z = s.integerMemory z := fun z => F2.2.2.2 z id
  have k24' : e3.core.ptrs 24 = p := (F2.1 24 (by decide)).trans k24
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, _⟩ :=
    nb1_s2 Q c0 Cb K Cp X3 hE ((((x : ℤ) - 2 * (y : ℤ)) % M) * M * 2) ((((y : ℤ)) % M) * 2) e3 s1 s2
    ((F2.1 0 (by decide)).trans k0) ((F2.1 1 (by decide)).trans k1) ((F2.1 2 (by decide)).trans k2)
    (by rw [(F2.1 17 (by decide)).trans k17, x31, I3]
        have := (hT _ xlt).1; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [(F2.1 18 (by decide)).trans k18, s4, I3]
        have := (hT _ ylt).2; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [s4]; exact Int.emod_nonneg _ hM.ne')
    (by rw [(F2.1 13 (by decide)).trans k13] <;> norm_num)
  refine ⟨u1 + 1 + u3 + 17, by omega, ?_⟩
  rw [show u1 + 1 + u3 + 17 = u1 + 1 + u3 + 17 from rfl, run_add, run_add, run_add, ← he1, ← he2, ← he3]
  refine ⟨w1, w2, by rw [w14, s3, o7, r3]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w4]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [w5]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [show (p + 1 : ℤ) = e3.core.ptrs 24 + 1 by rw [k24'], w11]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · rw [show (p + 9 : ℤ) = e3.core.ptrs 24 + 9 by rw [k24'], w12]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · refine f11_trans (f11_mono F2 (by decide) (subset_refl _) (fun _ h => h.elim) (fun _ h => h.elim))
      ⟨fun y' hy' => w8 y' (by rintro rfl; simp at hy') (by rintro rfl; simp at hy') (by rintro rfl; simp at hy')
      (by rintro rfl; simp at hy') (by rintro rfl; simp at hy'),
      fun y' _ => by rw [w9], fun z _ => by rw [w10],
      fun z hz => w13 z (by rw [k24']; intro h; exact hz (Or.inl h))
        (by rw [k24']; intro h; exact hz (Or.inr h))⟩

/-- Neighbour block 2 (`s = 2`): reduce `nx`, `ny` mod `m₂`, store the two occurrences. -/
lemma nbblk_2_2 (M : ℕ) (XB p : ℤ) (x y : ℕ) (s : State) (hpc : s.core.pc = 173) (hh : s.halted = false)
    (hV : VFix s M 2 XB p x y) (hT : VTab s M 2 XB) (hx : x < M) (hy : y < M)
    (cx : s.core.ptrs 31 = (x : ℤ) + (2 * (y : ℤ) + 1)) (cy : s.core.ptrs 32 = (y : ℤ)) :
    ∃ u, u ≤ 51 ∧ (run Q s detTape u).core.pc = 203 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 31 = (x : ℤ) - (2 * (y : ℤ) + 1) ∧
      (run Q s detTape u).core.ptrs 32 = (y : ℤ) ∧
      (run Q s detTape u).integerMemory (p + 2) = nbEnc M 2 x y 2 ∧
      (run Q s detTape u).integerMemory (p + 10) = nbEnc M 2 x y 2 + (2 - 1) ∧
      F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun z => z = p + 2 ∨ z = p + 10) s (run Q s detTape u) := by
  obtain ⟨k0, k1, k2, k11, k13, k17, k18, -, k24, -, -, -, -, -⟩ := id hV
  have hM : (0 : ℤ) < M := by omega
  obtain ⟨u1, hu1, r1, r2, r3, r4, rF⟩ := norm_AB (r := 31) (by decide) (by decide) (by decide) (by decide)
    (n173_sub Q c0 Cb K Cp X3 hE) (n173_ab Q c0 Cb K Cp X3 hE) (n173_add Q c0 Cb K Cp X3 hE)
    M ((x : ℤ) + (2 * (y : ℤ) + 1)) hM (by omega) (by omega) s hpc hh k0 k1 k2 k11 cx
  set e1 := run Q s detTape u1 with he1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, _⟩ := n173_out Q c0 Cb K Cp X3 hE e1 r1 r2
    ((rF.1 0 (by decide)).trans k0) ((rF.1 1 (by decide)).trans k1) ((rF.1 2 (by decide)).trans k2)
    (by rw [r4]; exact Int.emod_nonneg _ hM.ne')
  set e2 := run Q e1 detTape 1 with he2
  have F1 : F11 {31} ∅ (fun _ => False) (fun _ => False) s e2 :=
    f11_trans rF ⟨fun y' _ => by rw [o3], fun y' _ => by rw [o4], fun z _ => by rw [o5], fun z _ => by rw [o6]⟩
  obtain ⟨u3, hu3, s1, s2, s3, s4, sF⟩ := norm_AB (r := 32) (by decide) (by decide) (by decide) (by decide)
    (n180_sub Q c0 Cb K Cp X3 hE) (n180_ab Q c0 Cb K Cp X3 hE) (n180_add Q c0 Cb K Cp X3 hE)
    M ((y : ℤ)) hM (by omega) (by omega) e2 o1 o2 ((F1.1 0 (by decide)).trans k0) ((F1.1 1 (by decide)).trans k1)
    ((F1.1 2 (by decide)).trans k2) ((F1.1 11 (by decide)).trans k11) ((F1.1 32 (by decide)).trans cy)
  set e3 := run Q e2 detTape u3 with he3
  have F2 : F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun _ => False) s e3 :=
    f11_trans (f11_mono F1 (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
      (f11_mono sF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
  have x31 : e3.core.ptrs 31 = ((x : ℤ) + (2 * (y : ℤ) + 1)) % M := by rw [sF.1 31 (by decide), o3, r4]
  have xlt : (((x : ℤ) + (2 * (y : ℤ) + 1)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((x : ℤ) + (2 * (y : ℤ) + 1)) hM; have := Int.emod_nonneg ((x : ℤ) + (2 * (y : ℤ) + 1)) hM.ne'; omega
  have ylt : (((y : ℤ)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((y : ℤ)) hM; have := Int.emod_nonneg ((y : ℤ)) hM.ne'; omega
  have I3 : ∀ z, e3.integerMemory z = s.integerMemory z := fun z => F2.2.2.2 z id
  have k24' : e3.core.ptrs 24 = p := (F2.1 24 (by decide)).trans k24
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, _⟩ :=
    nb2_s2 Q c0 Cb K Cp X3 hE ((((x : ℤ) + (2 * (y : ℤ) + 1)) % M) * M * 2) ((((y : ℤ)) % M) * 2) e3 s1 s2
    ((F2.1 0 (by decide)).trans k0) ((F2.1 1 (by decide)).trans k1) ((F2.1 2 (by decide)).trans k2)
    (by rw [(F2.1 17 (by decide)).trans k17, x31, I3]
        have := (hT _ xlt).1; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [(F2.1 18 (by decide)).trans k18, s4, I3]
        have := (hT _ ylt).2; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [s4]; exact Int.emod_nonneg _ hM.ne')
    (by rw [(F2.1 13 (by decide)).trans k13] <;> norm_num)
  refine ⟨u1 + 1 + u3 + 17, by omega, ?_⟩
  rw [show u1 + 1 + u3 + 17 = u1 + 1 + u3 + 17 from rfl, run_add, run_add, run_add, ← he1, ← he2, ← he3]
  refine ⟨w1, w2, by rw [w14, s3, o7, r3]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w4]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [w5]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [show (p + 2 : ℤ) = e3.core.ptrs 24 + 2 by rw [k24'], w11]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · rw [show (p + 10 : ℤ) = e3.core.ptrs 24 + 10 by rw [k24'], w12]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · refine f11_trans (f11_mono F2 (by decide) (subset_refl _) (fun _ h => h.elim) (fun _ h => h.elim))
      ⟨fun y' hy' => w8 y' (by rintro rfl; simp at hy') (by rintro rfl; simp at hy') (by rintro rfl; simp at hy')
      (by rintro rfl; simp at hy') (by rintro rfl; simp at hy'),
      fun y' _ => by rw [w9], fun z _ => by rw [w10],
      fun z hz => w13 z (by rw [k24']; intro h; exact hz (Or.inl h))
        (by rw [k24']; intro h; exact hz (Or.inr h))⟩

/-- Neighbour block 3 (`s = 2`): reduce `nx`, `ny` mod `m₂`, store the two occurrences. -/
lemma nbblk_3_2 (M : ℕ) (XB p : ℤ) (x y : ℕ) (s : State) (hpc : s.core.pc = 203) (hh : s.halted = false)
    (hV : VFix s M 2 XB p x y) (hT : VTab s M 2 XB) (hx : x < M) (hy : y < M)
    (cx : s.core.ptrs 31 = (x : ℤ) - (2 * (y : ℤ) + 1)) (cy : s.core.ptrs 32 = (y : ℤ)) :
    ∃ u, u ≤ 51 ∧ (run Q s detTape u).core.pc = 233 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 31 = (x : ℤ) ∧
      (run Q s detTape u).core.ptrs 32 = (y : ℤ) + 2 * (x : ℤ) ∧
      (run Q s detTape u).integerMemory (p + 3) = nbEnc M 2 x y 3 ∧
      (run Q s detTape u).integerMemory (p + 11) = nbEnc M 2 x y 3 + (2 - 1) ∧
      F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun z => z = p + 3 ∨ z = p + 11) s (run Q s detTape u) := by
  obtain ⟨k0, k1, k2, k11, k13, k17, k18, -, k24, -, -, -, -, -⟩ := id hV
  have hM : (0 : ℤ) < M := by omega
  obtain ⟨u1, hu1, r1, r2, r3, r4, rF⟩ := norm_AB (r := 31) (by decide) (by decide) (by decide) (by decide)
    (n203_sub Q c0 Cb K Cp X3 hE) (n203_ab Q c0 Cb K Cp X3 hE) (n203_add Q c0 Cb K Cp X3 hE)
    M ((x : ℤ) - (2 * (y : ℤ) + 1)) hM (by omega) (by omega) s hpc hh k0 k1 k2 k11 cx
  set e1 := run Q s detTape u1 with he1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, _⟩ := n203_out Q c0 Cb K Cp X3 hE e1 r1 r2
    ((rF.1 0 (by decide)).trans k0) ((rF.1 1 (by decide)).trans k1) ((rF.1 2 (by decide)).trans k2)
    (by rw [r4]; exact Int.emod_nonneg _ hM.ne')
  set e2 := run Q e1 detTape 1 with he2
  have F1 : F11 {31} ∅ (fun _ => False) (fun _ => False) s e2 :=
    f11_trans rF ⟨fun y' _ => by rw [o3], fun y' _ => by rw [o4], fun z _ => by rw [o5], fun z _ => by rw [o6]⟩
  obtain ⟨u3, hu3, s1, s2, s3, s4, sF⟩ := norm_AB (r := 32) (by decide) (by decide) (by decide) (by decide)
    (n210_sub Q c0 Cb K Cp X3 hE) (n210_ab Q c0 Cb K Cp X3 hE) (n210_add Q c0 Cb K Cp X3 hE)
    M ((y : ℤ)) hM (by omega) (by omega) e2 o1 o2 ((F1.1 0 (by decide)).trans k0) ((F1.1 1 (by decide)).trans k1)
    ((F1.1 2 (by decide)).trans k2) ((F1.1 11 (by decide)).trans k11) ((F1.1 32 (by decide)).trans cy)
  set e3 := run Q e2 detTape u3 with he3
  have F2 : F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun _ => False) s e3 :=
    f11_trans (f11_mono F1 (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
      (f11_mono sF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
  have x31 : e3.core.ptrs 31 = ((x : ℤ) - (2 * (y : ℤ) + 1)) % M := by rw [sF.1 31 (by decide), o3, r4]
  have xlt : (((x : ℤ) - (2 * (y : ℤ) + 1)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((x : ℤ) - (2 * (y : ℤ) + 1)) hM; have := Int.emod_nonneg ((x : ℤ) - (2 * (y : ℤ) + 1)) hM.ne'; omega
  have ylt : (((y : ℤ)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((y : ℤ)) hM; have := Int.emod_nonneg ((y : ℤ)) hM.ne'; omega
  have I3 : ∀ z, e3.integerMemory z = s.integerMemory z := fun z => F2.2.2.2 z id
  have k24' : e3.core.ptrs 24 = p := (F2.1 24 (by decide)).trans k24
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, _⟩ :=
    nb3_s2 Q c0 Cb K Cp X3 hE ((((x : ℤ) - (2 * (y : ℤ) + 1)) % M) * M * 2) ((((y : ℤ)) % M) * 2) e3 s1 s2
    ((F2.1 0 (by decide)).trans k0) ((F2.1 1 (by decide)).trans k1) ((F2.1 2 (by decide)).trans k2)
    (by rw [(F2.1 17 (by decide)).trans k17, x31, I3]
        have := (hT _ xlt).1; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [(F2.1 18 (by decide)).trans k18, s4, I3]
        have := (hT _ ylt).2; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [s4]; exact Int.emod_nonneg _ hM.ne')
    (by rw [(F2.1 13 (by decide)).trans k13] <;> norm_num)
  refine ⟨u1 + 1 + u3 + 17, by omega, ?_⟩
  rw [show u1 + 1 + u3 + 17 = u1 + 1 + u3 + 17 from rfl, run_add, run_add, run_add, ← he1, ← he2, ← he3]
  refine ⟨w1, w2, by rw [w14, s3, o7, r3]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w4]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [w5]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [show (p + 3 : ℤ) = e3.core.ptrs 24 + 3 by rw [k24'], w11]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · rw [show (p + 11 : ℤ) = e3.core.ptrs 24 + 11 by rw [k24'], w12]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · refine f11_trans (f11_mono F2 (by decide) (subset_refl _) (fun _ h => h.elim) (fun _ h => h.elim))
      ⟨fun y' hy' => w8 y' (by rintro rfl; simp at hy') (by rintro rfl; simp at hy') (by rintro rfl; simp at hy')
      (by rintro rfl; simp at hy') (by rintro rfl; simp at hy'),
      fun y' _ => by rw [w9], fun z _ => by rw [w10],
      fun z hz => w13 z (by rw [k24']; intro h; exact hz (Or.inl h))
        (by rw [k24']; intro h; exact hz (Or.inr h))⟩

/-- Neighbour block 4 (`s = 2`): reduce `nx`, `ny` mod `m₂`, store the two occurrences. -/
lemma nbblk_4_2 (M : ℕ) (XB p : ℤ) (x y : ℕ) (s : State) (hpc : s.core.pc = 233) (hh : s.halted = false)
    (hV : VFix s M 2 XB p x y) (hT : VTab s M 2 XB) (hx : x < M) (hy : y < M)
    (cx : s.core.ptrs 31 = (x : ℤ)) (cy : s.core.ptrs 32 = (y : ℤ) + 2 * (x : ℤ)) :
    ∃ u, u ≤ 51 ∧ (run Q s detTape u).core.pc = 263 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 31 = (x : ℤ) ∧
      (run Q s detTape u).core.ptrs 32 = (y : ℤ) - 2 * (x : ℤ) ∧
      (run Q s detTape u).integerMemory (p + 4) = nbEnc M 2 x y 4 ∧
      (run Q s detTape u).integerMemory (p + 12) = nbEnc M 2 x y 4 + (2 - 1) ∧
      F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun z => z = p + 4 ∨ z = p + 12) s (run Q s detTape u) := by
  obtain ⟨k0, k1, k2, k11, k13, k17, k18, -, k24, -, -, -, -, -⟩ := id hV
  have hM : (0 : ℤ) < M := by omega
  obtain ⟨u1, hu1, r1, r2, r3, r4, rF⟩ := norm_AB (r := 31) (by decide) (by decide) (by decide) (by decide)
    (n233_sub Q c0 Cb K Cp X3 hE) (n233_ab Q c0 Cb K Cp X3 hE) (n233_add Q c0 Cb K Cp X3 hE)
    M ((x : ℤ)) hM (by omega) (by omega) s hpc hh k0 k1 k2 k11 cx
  set e1 := run Q s detTape u1 with he1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, _⟩ := n233_out Q c0 Cb K Cp X3 hE e1 r1 r2
    ((rF.1 0 (by decide)).trans k0) ((rF.1 1 (by decide)).trans k1) ((rF.1 2 (by decide)).trans k2)
    (by rw [r4]; exact Int.emod_nonneg _ hM.ne')
  set e2 := run Q e1 detTape 1 with he2
  have F1 : F11 {31} ∅ (fun _ => False) (fun _ => False) s e2 :=
    f11_trans rF ⟨fun y' _ => by rw [o3], fun y' _ => by rw [o4], fun z _ => by rw [o5], fun z _ => by rw [o6]⟩
  obtain ⟨u3, hu3, s1, s2, s3, s4, sF⟩ := norm_AB (r := 32) (by decide) (by decide) (by decide) (by decide)
    (n240_sub Q c0 Cb K Cp X3 hE) (n240_ab Q c0 Cb K Cp X3 hE) (n240_add Q c0 Cb K Cp X3 hE)
    M ((y : ℤ) + 2 * (x : ℤ)) hM (by omega) (by omega) e2 o1 o2 ((F1.1 0 (by decide)).trans k0) ((F1.1 1 (by decide)).trans k1)
    ((F1.1 2 (by decide)).trans k2) ((F1.1 11 (by decide)).trans k11) ((F1.1 32 (by decide)).trans cy)
  set e3 := run Q e2 detTape u3 with he3
  have F2 : F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun _ => False) s e3 :=
    f11_trans (f11_mono F1 (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
      (f11_mono sF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
  have x31 : e3.core.ptrs 31 = ((x : ℤ)) % M := by rw [sF.1 31 (by decide), o3, r4]
  have xlt : (((x : ℤ)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((x : ℤ)) hM; have := Int.emod_nonneg ((x : ℤ)) hM.ne'; omega
  have ylt : (((y : ℤ) + 2 * (x : ℤ)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((y : ℤ) + 2 * (x : ℤ)) hM; have := Int.emod_nonneg ((y : ℤ) + 2 * (x : ℤ)) hM.ne'; omega
  have I3 : ∀ z, e3.integerMemory z = s.integerMemory z := fun z => F2.2.2.2 z id
  have k24' : e3.core.ptrs 24 = p := (F2.1 24 (by decide)).trans k24
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, _⟩ :=
    nb4_s2 Q c0 Cb K Cp X3 hE ((((x : ℤ)) % M) * M * 2) ((((y : ℤ) + 2 * (x : ℤ)) % M) * 2) e3 s1 s2
    ((F2.1 0 (by decide)).trans k0) ((F2.1 1 (by decide)).trans k1) ((F2.1 2 (by decide)).trans k2)
    (by rw [(F2.1 17 (by decide)).trans k17, x31, I3]
        have := (hT _ xlt).1; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [(F2.1 18 (by decide)).trans k18, s4, I3]
        have := (hT _ ylt).2; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [s4]; exact Int.emod_nonneg _ hM.ne')
    (by rw [(F2.1 13 (by decide)).trans k13] <;> norm_num)
  refine ⟨u1 + 1 + u3 + 17, by omega, ?_⟩
  rw [show u1 + 1 + u3 + 17 = u1 + 1 + u3 + 17 from rfl, run_add, run_add, run_add, ← he1, ← he2, ← he3]
  refine ⟨w1, w2, by rw [w14, s3, o7, r3]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w4]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [w5]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [show (p + 4 : ℤ) = e3.core.ptrs 24 + 4 by rw [k24'], w11]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · rw [show (p + 12 : ℤ) = e3.core.ptrs 24 + 12 by rw [k24'], w12]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · refine f11_trans (f11_mono F2 (by decide) (subset_refl _) (fun _ h => h.elim) (fun _ h => h.elim))
      ⟨fun y' hy' => w8 y' (by rintro rfl; simp at hy') (by rintro rfl; simp at hy') (by rintro rfl; simp at hy')
      (by rintro rfl; simp at hy') (by rintro rfl; simp at hy'),
      fun y' _ => by rw [w9], fun z _ => by rw [w10],
      fun z hz => w13 z (by rw [k24']; intro h; exact hz (Or.inl h))
        (by rw [k24']; intro h; exact hz (Or.inr h))⟩

/-- Neighbour block 5 (`s = 2`): reduce `nx`, `ny` mod `m₂`, store the two occurrences. -/
lemma nbblk_5_2 (M : ℕ) (XB p : ℤ) (x y : ℕ) (s : State) (hpc : s.core.pc = 263) (hh : s.halted = false)
    (hV : VFix s M 2 XB p x y) (hT : VTab s M 2 XB) (hx : x < M) (hy : y < M)
    (cx : s.core.ptrs 31 = (x : ℤ)) (cy : s.core.ptrs 32 = (y : ℤ) - 2 * (x : ℤ)) :
    ∃ u, u ≤ 51 ∧ (run Q s detTape u).core.pc = 293 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 31 = (x : ℤ) ∧
      (run Q s detTape u).core.ptrs 32 = (y : ℤ) + (2 * (x : ℤ) + 1) ∧
      (run Q s detTape u).integerMemory (p + 5) = nbEnc M 2 x y 5 ∧
      (run Q s detTape u).integerMemory (p + 13) = nbEnc M 2 x y 5 + (2 - 1) ∧
      F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun z => z = p + 5 ∨ z = p + 13) s (run Q s detTape u) := by
  obtain ⟨k0, k1, k2, k11, k13, k17, k18, -, k24, -, -, -, -, -⟩ := id hV
  have hM : (0 : ℤ) < M := by omega
  obtain ⟨u1, hu1, r1, r2, r3, r4, rF⟩ := norm_AB (r := 31) (by decide) (by decide) (by decide) (by decide)
    (n263_sub Q c0 Cb K Cp X3 hE) (n263_ab Q c0 Cb K Cp X3 hE) (n263_add Q c0 Cb K Cp X3 hE)
    M ((x : ℤ)) hM (by omega) (by omega) s hpc hh k0 k1 k2 k11 cx
  set e1 := run Q s detTape u1 with he1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, _⟩ := n263_out Q c0 Cb K Cp X3 hE e1 r1 r2
    ((rF.1 0 (by decide)).trans k0) ((rF.1 1 (by decide)).trans k1) ((rF.1 2 (by decide)).trans k2)
    (by rw [r4]; exact Int.emod_nonneg _ hM.ne')
  set e2 := run Q e1 detTape 1 with he2
  have F1 : F11 {31} ∅ (fun _ => False) (fun _ => False) s e2 :=
    f11_trans rF ⟨fun y' _ => by rw [o3], fun y' _ => by rw [o4], fun z _ => by rw [o5], fun z _ => by rw [o6]⟩
  obtain ⟨u3, hu3, s1, s2, s3, s4, sF⟩ := norm_AB (r := 32) (by decide) (by decide) (by decide) (by decide)
    (n270_sub Q c0 Cb K Cp X3 hE) (n270_ab Q c0 Cb K Cp X3 hE) (n270_add Q c0 Cb K Cp X3 hE)
    M ((y : ℤ) - 2 * (x : ℤ)) hM (by omega) (by omega) e2 o1 o2 ((F1.1 0 (by decide)).trans k0) ((F1.1 1 (by decide)).trans k1)
    ((F1.1 2 (by decide)).trans k2) ((F1.1 11 (by decide)).trans k11) ((F1.1 32 (by decide)).trans cy)
  set e3 := run Q e2 detTape u3 with he3
  have F2 : F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun _ => False) s e3 :=
    f11_trans (f11_mono F1 (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
      (f11_mono sF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
  have x31 : e3.core.ptrs 31 = ((x : ℤ)) % M := by rw [sF.1 31 (by decide), o3, r4]
  have xlt : (((x : ℤ)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((x : ℤ)) hM; have := Int.emod_nonneg ((x : ℤ)) hM.ne'; omega
  have ylt : (((y : ℤ) - 2 * (x : ℤ)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((y : ℤ) - 2 * (x : ℤ)) hM; have := Int.emod_nonneg ((y : ℤ) - 2 * (x : ℤ)) hM.ne'; omega
  have I3 : ∀ z, e3.integerMemory z = s.integerMemory z := fun z => F2.2.2.2 z id
  have k24' : e3.core.ptrs 24 = p := (F2.1 24 (by decide)).trans k24
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, _⟩ :=
    nb5_s2 Q c0 Cb K Cp X3 hE ((((x : ℤ)) % M) * M * 2) ((((y : ℤ) - 2 * (x : ℤ)) % M) * 2) e3 s1 s2
    ((F2.1 0 (by decide)).trans k0) ((F2.1 1 (by decide)).trans k1) ((F2.1 2 (by decide)).trans k2)
    (by rw [(F2.1 17 (by decide)).trans k17, x31, I3]
        have := (hT _ xlt).1; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [(F2.1 18 (by decide)).trans k18, s4, I3]
        have := (hT _ ylt).2; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [s4]; exact Int.emod_nonneg _ hM.ne')
    (by rw [(F2.1 13 (by decide)).trans k13] <;> norm_num)
  refine ⟨u1 + 1 + u3 + 17, by omega, ?_⟩
  rw [show u1 + 1 + u3 + 17 = u1 + 1 + u3 + 17 from rfl, run_add, run_add, run_add, ← he1, ← he2, ← he3]
  refine ⟨w1, w2, by rw [w14, s3, o7, r3]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w4]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [w5]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [show (p + 5 : ℤ) = e3.core.ptrs 24 + 5 by rw [k24'], w11]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · rw [show (p + 13 : ℤ) = e3.core.ptrs 24 + 13 by rw [k24'], w12]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · refine f11_trans (f11_mono F2 (by decide) (subset_refl _) (fun _ h => h.elim) (fun _ h => h.elim))
      ⟨fun y' hy' => w8 y' (by rintro rfl; simp at hy') (by rintro rfl; simp at hy') (by rintro rfl; simp at hy')
      (by rintro rfl; simp at hy') (by rintro rfl; simp at hy'),
      fun y' _ => by rw [w9], fun z _ => by rw [w10],
      fun z hz => w13 z (by rw [k24']; intro h; exact hz (Or.inl h))
        (by rw [k24']; intro h; exact hz (Or.inr h))⟩

/-- Neighbour block 6 (`s = 2`): reduce `nx`, `ny` mod `m₂`, store the two occurrences. -/
lemma nbblk_6_2 (M : ℕ) (XB p : ℤ) (x y : ℕ) (s : State) (hpc : s.core.pc = 293) (hh : s.halted = false)
    (hV : VFix s M 2 XB p x y) (hT : VTab s M 2 XB) (hx : x < M) (hy : y < M)
    (cx : s.core.ptrs 31 = (x : ℤ)) (cy : s.core.ptrs 32 = (y : ℤ) + (2 * (x : ℤ) + 1)) :
    ∃ u, u ≤ 51 ∧ (run Q s detTape u).core.pc = 323 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 31 = (x : ℤ) ∧
      (run Q s detTape u).core.ptrs 32 = (y : ℤ) - (2 * (x : ℤ) + 1) ∧
      (run Q s detTape u).integerMemory (p + 6) = nbEnc M 2 x y 6 ∧
      (run Q s detTape u).integerMemory (p + 14) = nbEnc M 2 x y 6 + (2 - 1) ∧
      F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun z => z = p + 6 ∨ z = p + 14) s (run Q s detTape u) := by
  obtain ⟨k0, k1, k2, k11, k13, k17, k18, -, k24, -, -, -, -, -⟩ := id hV
  have hM : (0 : ℤ) < M := by omega
  obtain ⟨u1, hu1, r1, r2, r3, r4, rF⟩ := norm_AB (r := 31) (by decide) (by decide) (by decide) (by decide)
    (n293_sub Q c0 Cb K Cp X3 hE) (n293_ab Q c0 Cb K Cp X3 hE) (n293_add Q c0 Cb K Cp X3 hE)
    M ((x : ℤ)) hM (by omega) (by omega) s hpc hh k0 k1 k2 k11 cx
  set e1 := run Q s detTape u1 with he1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, _⟩ := n293_out Q c0 Cb K Cp X3 hE e1 r1 r2
    ((rF.1 0 (by decide)).trans k0) ((rF.1 1 (by decide)).trans k1) ((rF.1 2 (by decide)).trans k2)
    (by rw [r4]; exact Int.emod_nonneg _ hM.ne')
  set e2 := run Q e1 detTape 1 with he2
  have F1 : F11 {31} ∅ (fun _ => False) (fun _ => False) s e2 :=
    f11_trans rF ⟨fun y' _ => by rw [o3], fun y' _ => by rw [o4], fun z _ => by rw [o5], fun z _ => by rw [o6]⟩
  obtain ⟨u3, hu3, s1, s2, s3, s4, sF⟩ := norm_AB (r := 32) (by decide) (by decide) (by decide) (by decide)
    (n300_sub Q c0 Cb K Cp X3 hE) (n300_ab Q c0 Cb K Cp X3 hE) (n300_add Q c0 Cb K Cp X3 hE)
    M ((y : ℤ) + (2 * (x : ℤ) + 1)) hM (by omega) (by omega) e2 o1 o2 ((F1.1 0 (by decide)).trans k0) ((F1.1 1 (by decide)).trans k1)
    ((F1.1 2 (by decide)).trans k2) ((F1.1 11 (by decide)).trans k11) ((F1.1 32 (by decide)).trans cy)
  set e3 := run Q e2 detTape u3 with he3
  have F2 : F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun _ => False) s e3 :=
    f11_trans (f11_mono F1 (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
      (f11_mono sF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
  have x31 : e3.core.ptrs 31 = ((x : ℤ)) % M := by rw [sF.1 31 (by decide), o3, r4]
  have xlt : (((x : ℤ)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((x : ℤ)) hM; have := Int.emod_nonneg ((x : ℤ)) hM.ne'; omega
  have ylt : (((y : ℤ) + (2 * (x : ℤ) + 1)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((y : ℤ) + (2 * (x : ℤ) + 1)) hM; have := Int.emod_nonneg ((y : ℤ) + (2 * (x : ℤ) + 1)) hM.ne'; omega
  have I3 : ∀ z, e3.integerMemory z = s.integerMemory z := fun z => F2.2.2.2 z id
  have k24' : e3.core.ptrs 24 = p := (F2.1 24 (by decide)).trans k24
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, _⟩ :=
    nb6_s2 Q c0 Cb K Cp X3 hE ((((x : ℤ)) % M) * M * 2) ((((y : ℤ) + (2 * (x : ℤ) + 1)) % M) * 2) e3 s1 s2
    ((F2.1 0 (by decide)).trans k0) ((F2.1 1 (by decide)).trans k1) ((F2.1 2 (by decide)).trans k2)
    (by rw [(F2.1 17 (by decide)).trans k17, x31, I3]
        have := (hT _ xlt).1; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [(F2.1 18 (by decide)).trans k18, s4, I3]
        have := (hT _ ylt).2; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [s4]; exact Int.emod_nonneg _ hM.ne')
    (by rw [(F2.1 13 (by decide)).trans k13] <;> norm_num)
  refine ⟨u1 + 1 + u3 + 17, by omega, ?_⟩
  rw [show u1 + 1 + u3 + 17 = u1 + 1 + u3 + 17 from rfl, run_add, run_add, run_add, ← he1, ← he2, ← he3]
  refine ⟨w1, w2, by rw [w14, s3, o7, r3]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w4]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [w5]; obtain ⟨-, -, -, -, -, -, -, k19, -, k25, k27, k28, k29, k30⟩ := vfix_frame hV F2
    simp only [k19, k25, k27, k28, k29, k30]
  · rw [show (p + 6 : ℤ) = e3.core.ptrs 24 + 6 by rw [k24'], w11]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · rw [show (p + 14 : ℤ) = e3.core.ptrs 24 + 14 by rw [k24'], w12]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · refine f11_trans (f11_mono F2 (by decide) (subset_refl _) (fun _ h => h.elim) (fun _ h => h.elim))
      ⟨fun y' hy' => w8 y' (by rintro rfl; simp at hy') (by rintro rfl; simp at hy') (by rintro rfl; simp at hy')
      (by rintro rfl; simp at hy') (by rintro rfl; simp at hy'),
      fun y' _ => by rw [w9], fun z _ => by rw [w10],
      fun z hz => w13 z (by rw [k24']; intro h; exact hz (Or.inl h))
        (by rw [k24']; intro h; exact hz (Or.inr h))⟩

/-- Neighbour block 7 (`s = 2`): reduce `nx`, `ny` mod `m₂`, store the two occurrences. -/
lemma nbblk_7_2 (M : ℕ) (XB p : ℤ) (x y : ℕ) (s : State) (hpc : s.core.pc = 323) (hh : s.halted = false)
    (hV : VFix s M 2 XB p x y) (hT : VTab s M 2 XB) (hx : x < M) (hy : y < M)
    (cx : s.core.ptrs 31 = (x : ℤ)) (cy : s.core.ptrs 32 = (y : ℤ) - (2 * (x : ℤ) + 1)) :
    ∃ u, u ≤ 51 ∧ (run Q s detTape u).core.pc = 102 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 23 = s.core.ptrs 23 + 1 ∧ (run Q s detTape u).core.ptrs 24 = p + 16 ∧
      (run Q s detTape u).core.ptrs 26 = s.core.ptrs 26 + 1 ∧
      (run Q s detTape u).integerMemory (p + 7) = nbEnc M 2 x y 7 ∧
      (run Q s detTape u).integerMemory (p + 15) = nbEnc M 2 x y 7 + (2 - 1) ∧
      F11 {20, 23, 24, 26, 31, 32, 33, 34} ∅ (fun _ => False) (fun z => z = p + 7 ∨ z = p + 15) s (run Q s detTape u) := by
  obtain ⟨k0, k1, k2, k11, k13, k17, k18, -, k24, -, -, -, -, -⟩ := id hV
  have hM : (0 : ℤ) < M := by omega
  obtain ⟨u1, hu1, r1, r2, r3, r4, rF⟩ := norm_AB (r := 31) (by decide) (by decide) (by decide) (by decide)
    (n323_sub Q c0 Cb K Cp X3 hE) (n323_ab Q c0 Cb K Cp X3 hE) (n323_add Q c0 Cb K Cp X3 hE)
    M ((x : ℤ)) hM (by omega) (by omega) s hpc hh k0 k1 k2 k11 cx
  set e1 := run Q s detTape u1 with he1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, _⟩ := n323_out Q c0 Cb K Cp X3 hE e1 r1 r2
    ((rF.1 0 (by decide)).trans k0) ((rF.1 1 (by decide)).trans k1) ((rF.1 2 (by decide)).trans k2)
    (by rw [r4]; exact Int.emod_nonneg _ hM.ne')
  set e2 := run Q e1 detTape 1 with he2
  have F1 : F11 {31} ∅ (fun _ => False) (fun _ => False) s e2 :=
    f11_trans rF ⟨fun y' _ => by rw [o3], fun y' _ => by rw [o4], fun z _ => by rw [o5], fun z _ => by rw [o6]⟩
  obtain ⟨u3, hu3, s1, s2, s3, s4, sF⟩ := norm_AB (r := 32) (by decide) (by decide) (by decide) (by decide)
    (n330_sub Q c0 Cb K Cp X3 hE) (n330_ab Q c0 Cb K Cp X3 hE) (n330_add Q c0 Cb K Cp X3 hE)
    M ((y : ℤ) - (2 * (x : ℤ) + 1)) hM (by omega) (by omega) e2 o1 o2 ((F1.1 0 (by decide)).trans k0) ((F1.1 1 (by decide)).trans k1)
    ((F1.1 2 (by decide)).trans k2) ((F1.1 11 (by decide)).trans k11) ((F1.1 32 (by decide)).trans cy)
  set e3 := run Q e2 detTape u3 with he3
  have F2 : F11 {20, 31, 32, 33, 34} ∅ (fun _ => False) (fun _ => False) s e3 :=
    f11_trans (f11_mono F1 (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
      (f11_mono sF (by decide) (subset_refl _) (fun _ h => h) (fun _ h => h))
  have x31 : e3.core.ptrs 31 = ((x : ℤ)) % M := by rw [sF.1 31 (by decide), o3, r4]
  have xlt : (((x : ℤ)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((x : ℤ)) hM; have := Int.emod_nonneg ((x : ℤ)) hM.ne'; omega
  have ylt : (((y : ℤ) - (2 * (x : ℤ) + 1)) % M).toNat < M := by
    have := Int.emod_lt_of_pos ((y : ℤ) - (2 * (x : ℤ) + 1)) hM; have := Int.emod_nonneg ((y : ℤ) - (2 * (x : ℤ) + 1)) hM.ne'; omega
  have I3 : ∀ z, e3.integerMemory z = s.integerMemory z := fun z => F2.2.2.2 z id
  have k24' : e3.core.ptrs 24 = p := (F2.1 24 (by decide)).trans k24
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, _⟩ :=
    nb7_s2 Q c0 Cb K Cp X3 hE ((((x : ℤ)) % M) * M * 2) ((((y : ℤ) - (2 * (x : ℤ) + 1)) % M) * 2) e3 s1 s2
    ((F2.1 0 (by decide)).trans k0) ((F2.1 1 (by decide)).trans k1) ((F2.1 2 (by decide)).trans k2)
    (by rw [(F2.1 17 (by decide)).trans k17, x31, I3]
        have := (hT _ xlt).1; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [(F2.1 18 (by decide)).trans k18, s4, I3]
        have := (hT _ ylt).2; rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')] at this)
    (by rw [s4]; exact Int.emod_nonneg _ hM.ne')
    (by rw [(F2.1 13 (by decide)).trans k13] <;> norm_num)
  refine ⟨u1 + 1 + u3 + 20, by omega, ?_⟩
  rw [show u1 + 1 + u3 + 20 = u1 + 1 + u3 + 20 from rfl, run_add, run_add, run_add, ← he1, ← he2, ← he3]
  refine ⟨w1, w2, by rw [w15, s3, o7, r3]; ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w4, F2.1 23 (by decide)]
  · rw [w5, (vfix_frame hV F2).2.2.2.2.2.2.2.2.1]
  · rw [w6, F2.1 26 (by decide)]
  · rw [show (p + 7 : ℤ) = e3.core.ptrs 24 + 7 by rw [k24'], w12]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · rw [show (p + 15 : ℤ) = e3.core.ptrs 24 + 15 by rw [k24'], w13]
    simp only [nbEnc, nbRawX, nbRawY] <;> ring
  · refine f11_trans (f11_mono F2 (by decide) (subset_refl _) (fun _ h => h.elim) (fun _ h => h.elim))
      ⟨fun y' hy' => w9 y' (by rintro rfl; simp at hy') (by rintro rfl; simp at hy') (by rintro rfl; simp at hy')
      (by rintro rfl; simp at hy') (by rintro rfl; simp at hy') (by rintro rfl; simp at hy'),
      fun y' _ => by rw [w10], fun z _ => by rw [w11],
      fun z hz => w14 z (by rw [k24']; intro h; exact hz (Or.inl h))
        (by rw [k24']; intro h; exact hz (Or.inr h))⟩

/-- **One vertex** of the neighbour table, `s = 2`. -/
lemma outer_pre_nbr_vertex_s2 (M : ℕ) (XB nA p : ℤ) (x y b v : ℕ) (s : State) (hpc : s.core.pc = 102)
    (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2)
    (h11 : s.core.ptrs 11 = M) (h13 : s.core.ptrs 13 = 2) (h17 : s.core.ptrs 17 = XB)
    (h18 : s.core.ptrs 18 = XB + M) (h19 : s.core.ptrs 19 = x) (h22 : s.core.ptrs 22 = nA)
    (h23 : s.core.ptrs 23 = v) (h24 : s.core.ptrs 24 = p) (h25 : s.core.ptrs 25 = y)
    (h26 : s.core.ptrs 26 = b) (hb : b < 2) (hx : x < M) (hy : y < M) (hT : VTab s M 2 XB)
    (hs1 : XB + 2 * M ≤ p) (hs2 : p + 16 ≤ nA) :
    ∃ u, u ≤ 420 ∧ (run Q s detTape u).core.pc = 102 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 23 = v + 1 ∧ (run Q s detTape u).core.ptrs 24 = p + 16 ∧
      (run Q s detTape u).core.ptrs 26 = b + 1 ∧
      (run Q s detTape u).integerMemory (nA + v) = p ∧
      (∀ o : ℕ, o < 8 → (run Q s detTape u).integerMemory (p + o) = nbEnc M 2 x y o ∧
        (run Q s detTape u).integerMemory (p + o + 8) = nbEnc M 2 x y o + (2 - 1)) ∧
      F11 {20, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34} ∅ (fun _z => False)
        (fun z => z = nA + v ∨ (p ≤ z ∧ z < p + 16)) s (run Q s detTape u) := by
  have hM : (0 : ℤ) < M := by omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, _⟩ :=
    vb_head Q c0 Cb K Cp X3 hE s hpc hh h0 h1 h2 (by rw [h26, h13]; exact_mod_cast hb)
  set t0 := run Q s detTape 11 with ht0
  have P0 : ∀ y', y' ≠ 20 → y' ≠ 27 → y' ≠ 28 → y' ≠ 29 → y' ≠ 30 → y' ≠ 31 → y' ≠ 32 →
      t0.core.ptrs y' = s.core.ptrs y' := a10
  have V0 : VFix t0 M 2 XB p x y := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [a4, h19], by rw [a5, h25], by rw [a6, h19],
      by rw [a7, h25]⟩ <;>
    · rw [P0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; assumption
  have T0 : VTab t0 M 2 XB := fun j hj => by
    rw [a14 _ (by rw [h22, h23]; omega), a14 _ (by rw [h22, h23]; omega)]; exact hT j hj

  obtain ⟨u0, hu0, b0_1, b0_2, b0_3, b0_4, b0_5, b0_6, b0_7, b0_8⟩ := nbblk_0_2 Q c0 Cb K Cp X3 hE M XB p x y t0 a1 a2
    V0 T0 hx hy (by rw [a8, h19, h25]) (by rw [a9, h25])
  set t1 := run Q t0 detTape u0 with ht1
  have c1x := b0_4
  have c1y := b0_5
  have V1 : VFix t1 M 2 XB p x y := vfix_frame V0 b0_8
  have T1 : VTab t1 M 2 XB := fun j hj => by
    rw [b0_8.2.2.2 _ (by rintro (h | h) <;> omega), b0_8.2.2.2 _ (by rintro (h | h) <;> omega)]
    exact T0 j hj
  obtain ⟨u1, hu1, b1_1, b1_2, b1_3, b1_4, b1_5, b1_6, b1_7, b1_8⟩ := nbblk_1_2 Q c0 Cb K Cp X3 hE M XB p x y t1 b0_1 b0_2
    V1 T1 hx hy (c1x) (c1y)
  set t2 := run Q t1 detTape u1 with ht2
  have c2x := b1_4
  have c2y := b1_5
  have V2 : VFix t2 M 2 XB p x y := vfix_frame V1 b1_8
  have T2 : VTab t2 M 2 XB := fun j hj => by
    rw [b1_8.2.2.2 _ (by rintro (h | h) <;> omega), b1_8.2.2.2 _ (by rintro (h | h) <;> omega)]
    exact T1 j hj
  obtain ⟨u2, hu2, b2_1, b2_2, b2_3, b2_4, b2_5, b2_6, b2_7, b2_8⟩ := nbblk_2_2 Q c0 Cb K Cp X3 hE M XB p x y t2 b1_1 b1_2
    V2 T2 hx hy (c2x) (c2y)
  set t3 := run Q t2 detTape u2 with ht3
  have c3x := b2_4
  have c3y := b2_5
  have V3 : VFix t3 M 2 XB p x y := vfix_frame V2 b2_8
  have T3 : VTab t3 M 2 XB := fun j hj => by
    rw [b2_8.2.2.2 _ (by rintro (h | h) <;> omega), b2_8.2.2.2 _ (by rintro (h | h) <;> omega)]
    exact T2 j hj
  obtain ⟨u3, hu3, b3_1, b3_2, b3_3, b3_4, b3_5, b3_6, b3_7, b3_8⟩ := nbblk_3_2 Q c0 Cb K Cp X3 hE M XB p x y t3 b2_1 b2_2
    V3 T3 hx hy (c3x) (c3y)
  set t4 := run Q t3 detTape u3 with ht4
  have c4x := b3_4
  have c4y := b3_5
  have V4 : VFix t4 M 2 XB p x y := vfix_frame V3 b3_8
  have T4 : VTab t4 M 2 XB := fun j hj => by
    rw [b3_8.2.2.2 _ (by rintro (h | h) <;> omega), b3_8.2.2.2 _ (by rintro (h | h) <;> omega)]
    exact T3 j hj
  obtain ⟨u4, hu4, b4_1, b4_2, b4_3, b4_4, b4_5, b4_6, b4_7, b4_8⟩ := nbblk_4_2 Q c0 Cb K Cp X3 hE M XB p x y t4 b3_1 b3_2
    V4 T4 hx hy (c4x) (c4y)
  set t5 := run Q t4 detTape u4 with ht5
  have c5x := b4_4
  have c5y := b4_5
  have V5 : VFix t5 M 2 XB p x y := vfix_frame V4 b4_8
  have T5 : VTab t5 M 2 XB := fun j hj => by
    rw [b4_8.2.2.2 _ (by rintro (h | h) <;> omega), b4_8.2.2.2 _ (by rintro (h | h) <;> omega)]
    exact T4 j hj
  obtain ⟨u5, hu5, b5_1, b5_2, b5_3, b5_4, b5_5, b5_6, b5_7, b5_8⟩ := nbblk_5_2 Q c0 Cb K Cp X3 hE M XB p x y t5 b4_1 b4_2
    V5 T5 hx hy (c5x) (c5y)
  set t6 := run Q t5 detTape u5 with ht6
  have c6x := b5_4
  have c6y := b5_5
  have V6 : VFix t6 M 2 XB p x y := vfix_frame V5 b5_8
  have T6 : VTab t6 M 2 XB := fun j hj => by
    rw [b5_8.2.2.2 _ (by rintro (h | h) <;> omega), b5_8.2.2.2 _ (by rintro (h | h) <;> omega)]
    exact T5 j hj
  obtain ⟨u6, hu6, b6_1, b6_2, b6_3, b6_4, b6_5, b6_6, b6_7, b6_8⟩ := nbblk_6_2 Q c0 Cb K Cp X3 hE M XB p x y t6 b5_1 b5_2
    V6 T6 hx hy (c6x) (c6y)
  set t7 := run Q t6 detTape u6 with ht7
  have c7x := b6_4
  have c7y := b6_5
  have V7 : VFix t7 M 2 XB p x y := vfix_frame V6 b6_8
  have T7 : VTab t7 M 2 XB := fun j hj => by
    rw [b6_8.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega)]
    exact T6 j hj
  obtain ⟨u7, hu7, b7_1, b7_2, b7_3, b7_4, b7_5, b7_6, b7_7, b7_8, b7_9⟩ := nbblk_7_2 Q c0 Cb K Cp X3 hE M XB p x y t7 b6_1 b6_2
    V7 T7 hx hy (c7x) (c7y)
  set t8 := run Q t7 detTape u7 with ht8
  have hrun : run Q s detTape (11 + u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7) = t8 := by simp only [run_add]; rfl
  refine ⟨11 + u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7, by omega, ?_⟩
  rw [hrun]
  refine ⟨b7_1, b7_2, by rw [b7_3, b6_3, b5_3, b4_3, b3_3, b2_3, b1_3, b0_3, a15]; ring, ?_, b7_5, ?_, ?_, ?_, ?_⟩
  · rw [b7_4, b6_8.1 23 (by decide), b5_8.1 23 (by decide), b4_8.1 23 (by decide), b3_8.1 23 (by decide), b2_8.1 23 (by decide), b1_8.1 23 (by decide), b0_8.1 23 (by decide), P0 23 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h23]
  · rw [b7_6, b6_8.1 26 (by decide), b5_8.1 26 (by decide), b4_8.1 26 (by decide), b3_8.1 26 (by decide), b2_8.1 26 (by decide), b1_8.1 26 (by decide), b0_8.1 26 (by decide), P0 26 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h26]
  · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega), b5_8.2.2.2 _ (by rintro (h | h) <;> omega), b4_8.2.2.2 _ (by rintro (h | h) <;> omega), b3_8.2.2.2 _ (by rintro (h | h) <;> omega), b2_8.2.2.2 _ (by rintro (h | h) <;> omega), b1_8.2.2.2 _ (by rintro (h | h) <;> omega), b0_8.2.2.2 _ (by rintro (h | h) <;> omega),
      show nA + (v : ℤ) = s.core.ptrs 22 + s.core.ptrs 23 by rw [h22, h23], a13, h24]
  · intro o ho
    interval_cases o
    · constructor
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega), b5_8.2.2.2 _ (by rintro (h | h) <;> omega), b4_8.2.2.2 _ (by rintro (h | h) <;> omega), b3_8.2.2.2 _ (by rintro (h | h) <;> omega), b2_8.2.2.2 _ (by rintro (h | h) <;> omega), b1_8.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b0_6 using 2 <;> push_cast <;> ring
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega), b5_8.2.2.2 _ (by rintro (h | h) <;> omega), b4_8.2.2.2 _ (by rintro (h | h) <;> omega), b3_8.2.2.2 _ (by rintro (h | h) <;> omega), b2_8.2.2.2 _ (by rintro (h | h) <;> omega), b1_8.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b0_7 using 2 <;> push_cast <;> ring
    · constructor
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega), b5_8.2.2.2 _ (by rintro (h | h) <;> omega), b4_8.2.2.2 _ (by rintro (h | h) <;> omega), b3_8.2.2.2 _ (by rintro (h | h) <;> omega), b2_8.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b1_6 using 2 <;> push_cast <;> ring
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega), b5_8.2.2.2 _ (by rintro (h | h) <;> omega), b4_8.2.2.2 _ (by rintro (h | h) <;> omega), b3_8.2.2.2 _ (by rintro (h | h) <;> omega), b2_8.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b1_7 using 2 <;> push_cast <;> ring
    · constructor
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega), b5_8.2.2.2 _ (by rintro (h | h) <;> omega), b4_8.2.2.2 _ (by rintro (h | h) <;> omega), b3_8.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b2_6 using 2 <;> push_cast <;> ring
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega), b5_8.2.2.2 _ (by rintro (h | h) <;> omega), b4_8.2.2.2 _ (by rintro (h | h) <;> omega), b3_8.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b2_7 using 2 <;> push_cast <;> ring
    · constructor
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega), b5_8.2.2.2 _ (by rintro (h | h) <;> omega), b4_8.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b3_6 using 2 <;> push_cast <;> ring
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega), b5_8.2.2.2 _ (by rintro (h | h) <;> omega), b4_8.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b3_7 using 2 <;> push_cast <;> ring
    · constructor
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega), b5_8.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b4_6 using 2 <;> push_cast <;> ring
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega), b5_8.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b4_7 using 2 <;> push_cast <;> ring
    · constructor
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b5_6 using 2 <;> push_cast <;> ring
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega), b6_8.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b5_7 using 2 <;> push_cast <;> ring
    · constructor
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b6_6 using 2 <;> push_cast <;> ring
      · rw [b7_9.2.2.2 _ (by rintro (h | h) <;> omega)]; convert b6_7 using 2 <;> push_cast <;> ring
    · constructor
      · convert b7_7 using 2 <;> push_cast <;> ring
      · convert b7_8 using 2 <;> push_cast <;> ring
  · refine ⟨fun y' hy' => ?_, fun y' _ => ?_, fun z _ => ?_, fun z hz => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
      obtain ⟨y20, y23, y24, y26, y27, y28, y29, y30, y31, y32, y33, y34⟩ := hy'
      rw [b7_9.1 y' (by simp [y20, y23, y24, y26, y31, y32, y33, y34]), b6_8.1 y' (by simp [y20, y31, y32, y33, y34]), b5_8.1 y' (by simp [y20, y31, y32, y33, y34]), b4_8.1 y' (by simp [y20, y31, y32, y33, y34]), b3_8.1 y' (by simp [y20, y31, y32, y33, y34]), b2_8.1 y' (by simp [y20, y31, y32, y33, y34]), b1_8.1 y' (by simp [y20, y31, y32, y33, y34]), b0_8.1 y' (by simp [y20, y31, y32, y33, y34]),
        P0 y' y20 y27 y28 y29 y30 y31 y32]
    · rw [b7_9.2.1 y' (by simp), b6_8.2.1 y' (by simp), b5_8.2.1 y' (by simp), b4_8.2.1 y' (by simp), b3_8.2.1 y' (by simp), b2_8.2.1 y' (by simp), b1_8.2.1 y' (by simp), b0_8.2.1 y' (by simp), a11]
    · rw [b7_9.2.2.1 z id, b6_8.2.2.1 z id, b5_8.2.2.1 z id, b4_8.2.2.1 z id, b3_8.2.2.1 z id, b2_8.2.2.1 z id, b1_8.2.2.1 z id, b0_8.2.2.1 z id, a12]
    · rw [b7_9.2.2.2 z (by rintro (h | h) <;> apply hz <;> right <;> constructor <;> omega), b6_8.2.2.2 z (by rintro (h | h) <;> apply hz <;> right <;> constructor <;> omega), b5_8.2.2.2 z (by rintro (h | h) <;> apply hz <;> right <;> constructor <;> omega), b4_8.2.2.2 z (by rintro (h | h) <;> apply hz <;> right <;> constructor <;> omega), b3_8.2.2.2 z (by rintro (h | h) <;> apply hz <;> right <;> constructor <;> omega), b2_8.2.2.2 z (by rintro (h | h) <;> apply hz <;> right <;> constructor <;> omega), b1_8.2.2.2 z (by rintro (h | h) <;> apply hz <;> right <;> constructor <;> omega), b0_8.2.2.2 z (by rintro (h | h) <;> apply hz <;> right <;> constructor <;> omega),
        a14 z (by rw [h22, h23]; intro h; exact hz (Or.inl h))]

end DetANN.Thm11

theorem solution : type_of% @DetANN.Thm11.outer_pre_nbr_vertex_s2 := @DetANN.Thm11.outer_pre_nbr_vertex_s2
