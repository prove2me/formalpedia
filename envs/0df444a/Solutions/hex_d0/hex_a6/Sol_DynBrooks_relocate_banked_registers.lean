-- Prove2me | solution 1 for DynBrooks.relocate_banked_registers
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:12:49.244906+00:00
-- url     : https://prove2.me/submissions/2ed7ad55-0ab4-40e1-b40f-1b272e407a28

import Definitions.hex_e2.hex_ad.Def_DynBrooks_RelocateBankRegisters

open DynBrooks

private theorem next {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (n : ℕ) :
    bankRun L ω c (n+1)=bankStep L ω (bankRun L ω c n) :=
  Function.iterate_succ_apply' _ _ _

private theorem updateView {w b : ℕ} {f g : ℕ → BitVec w} (hr : ∀ i, g (b+i)=f i)
    (i : ℕ) (x : BitVec w) : ∀ a, Function.update g (b+i) x (b+a) = Function.update f i x a := by
  intro a
  by_cases ha : a=i <;> simp [ha,Function.update,hr]

private theorem belowReg {w b : ℕ} (g : ℕ → BitVec w) (i : ℕ) (x : BitVec w) : ∀ a<b,
    Function.update g (b+i) x a = g a := by
  intro a ha
  exact Function.update_of_ne (by omega) _ _

private theorem keyView {w b : ℕ} {c d : BankConfig w} (hv : BankRegView b c d) (key : BankKey) :
    (key.offsetRegs b).eval d.cpu = key.eval c.cpu := by
  cases key <;> simp [BankKey.offsetRegs,BankKey.eval,hv.regs]

private def Keep {w : ℕ} (b : ℕ) (d e : BankConfig w) := ∀ a<b, e.cpu.mem a=d.cpu.mem a

set_option linter.unusedSimpArgs false in
private theorem one {w b : ℕ} (L H : BankProgram) (ω : ℕ → BitVec w) (c d : BankConfig w)
    (hv : BankRegView b c d) (direct : ∀ op ∈ L[c.cpu.pc]?, op.direct)
    (link : H[c.cpu.pc]?=(L[c.cpu.pc]?).map (BankInstr.offsetRegs b)) :
    BankRegView b (bankStep L ω c) (bankStep H ω d) ∧ Keep b d (bankStep H ω d) := by
  have other : ∀ j, bankKeys d j=bankKeys c j := fun j => by simp only [bankKeys,hv.cells]
  cases hs : L[c.cpu.pc]? with
  | none =>
    have hh : H[d.cpu.pc]?=none := by simpa only [hv.pc,hs,Option.map_none] using link
    simpa [bankStep,hs,hh,Keep] using (show BankRegView b c d ∧ (∀ a<b,d.cpu.mem a=d.cpu.mem a) from ⟨hv,by simp⟩)
  | some op =>
    have hm : H[d.cpu.pc]?=some (op.offsetRegs b) := by simpa only [hv.pc,hs,Option.map_some] using link
    have hd := direct op (by simp [hs])
    cases op with
    | fetch j key i =>
      simp only [bankStep,hs,hm,BankInstr.offsetRegs,keyView hv,hv.cells]
      exact ⟨⟨by simp [Config.assign,hv.pc],updateView hv.regs _ _,rfl,hv.input,hv.output,hv.coins⟩,
        belowReg _ _ _⟩
    | put j key i =>
      simp only [bankStep,hs,hm,BankInstr.offsetRegs,keyView hv,hv.cells,hv.regs]
      exact ⟨⟨by simp [hv.pc],hv.regs,rfl,hv.input,hv.output,hv.coins⟩,fun _ _ => rfl⟩
    | count j i =>
      simp only [bankStep,hs,hm,BankInstr.offsetRegs,other]
      exact ⟨⟨by simp [Config.assign,hv.pc],updateView hv.regs _ _,hv.cells,hv.input,hv.output,hv.coins⟩,
        belowReg _ _ _⟩
    | pop j =>
      simp only [bankStep,hs,hm,BankInstr.offsetRegs,other,hv.cells]
      exact ⟨⟨by simp [hv.pc],hv.regs,rfl,hv.input,hv.output,hv.coins⟩,fun _ _ => rfl⟩
    | core op =>
      have hm' : H[d.cpu.pc]?=some (.core (op.offsetRegs b)) := hm
      cases op with
      | one i | add i j k | sub i j k | mul i j k | udiv i j k | umod i j k | band i j k | bor i j k | bxor i j k | shl i j k | shr i j k =>
        simp only [bankStep,hs,hm',step,List.getElem?_map,hs,hm',Option.map_some,
          BankInstr.coreOpcode,Instr.offsetRegs,hv.regs]
        exact ⟨⟨by simp [Config.assign,hv.pc],updateView hv.regs _ _,hv.cells,hv.input,hv.output,hv.coins⟩,
          belowReg _ _ _⟩
      | load i j | store i j => exact False.elim hd
      | bltz i l =>
        simp only [bankStep,hs,hm',step,List.getElem?_map,hs,hm',Option.map_some,BankInstr.coreOpcode,Instr.offsetRegs,hv.regs]
        cases hsign : (c.cpu.mem i).msb <;> simp only [hsign,Bool.false_eq_true,if_false,if_true] <;>
          exact ⟨⟨by simp [hv.pc],hv.regs,hv.cells,hv.input,hv.output,hv.coins⟩,fun _ _ => rfl⟩
      | jmp l =>
        simp only [bankStep,hs,hm',step,List.getElem?_map,hs,hm',Option.map_some,BankInstr.coreOpcode,Instr.offsetRegs]
        exact ⟨⟨rfl,hv.regs,hv.cells,hv.input,hv.output,hv.coins⟩,fun _ _ => rfl⟩
      | coin i =>
        simp only [bankStep,hs,hm',step,List.getElem?_map,hs,hm',Option.map_some,BankInstr.coreOpcode,Instr.offsetRegs,hv.coins]
        exact ⟨⟨by simp [Config.assign,hv.pc],updateView hv.regs _ _,hv.cells,hv.input,hv.output,rfl⟩,
          belowReg _ _ _⟩
      | read i =>
        simp only [bankStep,hs,hm',step,List.getElem?_map,hs,hm',Option.map_some,BankInstr.coreOpcode,Instr.offsetRegs,hv.input]
        cases hi : c.cpu.input with
        | nil => exact ⟨hv,fun _ _ => rfl⟩
        | cons x rest =>
          exact ⟨⟨by simp [Config.assign,hv.pc],updateView hv.regs _ _,hv.cells,rfl,hv.output,hv.coins⟩,
            belowReg _ _ _⟩
      | write i =>
        simp only [bankStep,hs,hm',step,List.getElem?_map,hs,hm',Option.map_some,BankInstr.coreOpcode,Instr.offsetRegs,
          hv.regs,hv.output]
        exact ⟨⟨by simp [hv.pc],hv.regs,hv.cells,hv.input,rfl,hv.coins⟩,fun _ _ => rfl⟩
      | halt =>
        simp only [bankStep,hs,hm',step,List.getElem?_map,hs,hm',Option.map_some,BankInstr.coreOpcode,Instr.offsetRegs]
        exact ⟨hv,fun _ _ => rfl⟩

theorem solution : BankRegLinkSpec := by
  intro L H b w ω c d n hview hlink i hi
  induction i with
  | zero => exact ⟨hview,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨hv,hl⟩ := ih (by omega)
    obtain ⟨hd,hcode⟩ := hlink i (by omega)
    obtain ⟨hv',hs⟩ := one L H ω _ _ hv hd hcode
    rw [next,next]
    exact ⟨hv',fun a ha => (hs a ha).trans (hl a ha)⟩
