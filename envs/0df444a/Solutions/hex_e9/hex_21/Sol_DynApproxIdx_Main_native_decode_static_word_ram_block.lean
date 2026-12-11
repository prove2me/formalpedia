-- Prove2me | solution 1 for DynApproxIdx.Main.native_decode_static_word_ram_block
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:15:49.6356+00:00
-- url     : https://prove2.me/submissions/bcd0a5c5-6d37-42d3-b951-481a86dd2ed3

import Definitions.hex_6c.hex_02.Def_DynApproxIdx_Main_NativeDecodeStaticBlock

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeDecodeStaticBlock
open DynApproxIdx.Main.NativeSharedBuildStep (decode)

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega
private theorem primSpec (p : Prim) (limit : ℕ) (h : primitive p) :
    ∃ o,decode p.instr=some o ∧ ready limit o := by
  cases p <;> try contradiction
  all_goals simp [Prim.instr,decode,ready,NativeSharedBuildStep.Op.regs,NativeSharedBuildStep.Op.jumps,primitive] at h ⊢
  all_goals tauto
private theorem extend {i : Instr} {limit cap : ℕ}
    (h : ∃o,decode i=some o ∧ ready limit o) (bigger : limit ≤ cap) :
    ∃o,decode i=some o ∧ ready cap o := by
  obtain ⟨o,eq,reg,hit⟩:=h
  exact ⟨o,eq,reg,fun j hj=>(hit j hj).trans bigger⟩
private theorem branch (i j limit : ℕ) (iFit : i<128) (jFit : j≤limit) :
    ∃o,decode (.bltz i j)=some o ∧ ready limit o := by
  refine ⟨.branch i j,rfl,?_⟩
  simp [ready,NativeSharedBuildStep.Op.regs,NativeSharedBuildStep.Op.jumps,iFit,jFit]
private theorem jump (j limit : ℕ) (jFit : j≤limit) :
    ∃o,decode (.jmp j)=some o ∧ ready limit o := by
  refine ⟨.jump j,rfl,?_⟩
  simp [ready,NativeSharedBuildStep.Op.regs,NativeSharedBuildStep.Op.jumps,jFit]
private theorem instruction (b : Block) (pc : ℕ) (h : safe b) (i : Instr) (inside : i∈b.code pc) :
    ∃o,decode i=some o ∧ ready (pc+b.size) o := by
  induction b generalizing pc with
  | skip => simp [Block.code] at inside
  | prim p =>
    have eq : i=p.instr := by simpa [Block.code] using inside
    subst i
    exact primSpec p _ h
  | seq a b left right =>
    rcases List.mem_append.mp inside with ha|hb
    · exact extend (left pc h.1 ha) (by simp [Block.size] <;> omega)
    · exact extend (right (pc+a.size) h.2 hb) (by simp [Block.size] <;> omega)
  | branch r a b left right =>
    simp only [Block.code,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at inside
    rcases inside with ((rfl|inB)|rfl)|inA
    · exact branch r _ _ h.1 (by simp [Block.size] <;> omega)
    · exact extend (right (pc+1) h.2.2 inB) (by simp [Block.size] <;> omega)
    · exact jump _ _ le_rfl
    · exact extend (left (pc+2+b.size) h.2.1 inA) (by simp [Block.size] <;> omega)
  | loop r b inductionStep =>
    simp only [Block.code,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at inside
    rcases inside with ((rfl|rfl)|inB)|rfl
    · exact branch r _ _ h.1 (by simp [Block.size] <;> omega)
    · exact jump _ _ le_rfl
    · exact extend (inductionStep (pc+2) h.2 inB) (by simp [Block.size] <;> omega)
    · exact jump _ _ (by simp)

theorem solution : NativeDecodeStaticBlock.Spec := by
  refine ⟨fun b pc h=>⟨lengthCode b pc,instruction b pc h⟩,?_⟩
  intro b ok
  have length : (translated b 0).length=b.size := by simp [translated,lengthCode]
  refine ⟨length,?_,?_⟩
  · intro j o hit
    unfold translated at hit
    rw [List.getElem?_map] at hit
    cases row : (b.code 0)[j]? with
    | none => simp [row] at hit
    | some i =>
      have mem : i∈b.code 0 := List.mem_of_getElem? row
      obtain ⟨x,yes,_⟩:=instruction b 0 ok i mem
      simp [row,yes] at hit
      exact ⟨i,rfl,yes.trans (congrArg some hit)⟩
  · intro o h
    obtain ⟨i,hi,eq⟩:=List.mem_map.mp h
    obtain ⟨x,yes,fit⟩:=instruction b 0 ok i hi
    simp [yes] at eq
    simpa [←eq] using fit
