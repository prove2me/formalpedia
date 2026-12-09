-- Prove2me | solution 1 for DynBrooks.banked_source_instruction_step
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:40:33.185472+00:00
-- url     : https://prove2.me/submissions/bc3d296c-aca2-40b9-9aa4-335440d77c26

import Definitions.hex_ce.hex_45.Def_DynBrooks_BankedSourceStep

open DynBrooks

private theorem nextBank {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (n : ℕ) :
    bankRun L ω c (n+1) = bankStep L ω (bankRun L ω c n) :=
  Function.iterate_succ_apply' _ _ _

private def jumpState {w : ℕ} (c : BankConfig w) (dst : ℕ) : BankConfig w :=
  {c with cpu := {c.cpu with pc:=dst}}

private theorem jumpStep {w : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (l : ℕ) (h : L[c.cpu.pc]? = some (.core (.jmp l))) :
    bankStep L ω c = jumpState c l := by
  simp [bankStep,step,h,List.getElem?_map,BankInstr.coreOpcode,jumpState]

private theorem bankSpace {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (key : ℕ × ℕ) (v : BitVec w) :
    (f.update key v).support.card ≤ f.support.card+1 :=
  (Finset.card_le_card (Finsupp.support_update_subset f key (b:=v))).trans (Finset.card_insert_le _ _)

private theorem bankWrite {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (g : ℕ → BitVec w)
    (b i : ℕ) (v : BitVec w) (hg : ∀ a, f (b,a) = g a) (a : ℕ) :
    (f.update (b,i) v) (b,a) = Function.update g i v a := by
  by_cases h : a = i <;> simp_all [Finsupp.update_apply,Function.update]

private theorem bankFrame {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (b i : ℕ) (v : BitVec w) :
    ∀ b' ≠ b, ∀ a, (f.update (b,i) v) (b',a) = f (b',a) := by
  intro b' h a
  simp [Finsupp.update_apply,h]

private theorem dataStreams {w : ℕ} {R : Program} {s : Config w} {η : ℕ → BitVec w}
    (o : BankDataOp) (h : R[s.pc]? = some o.source) :
    (step R η s).input = s.input ∧ (step R η s).output = s.output ∧ (step R η s).coinPos = s.coinPos := by
  cases o with
  | one i | load i j | store i j => simp [step,h,BankDataOp.source,Config.assign]
  | binary op i j k => cases op <;> simp_all [step,BankDataOp.source,BankALU.code,Config.assign]

set_option linter.unusedSimpArgs false in
private theorem actualStep (hdata : BankDataBlockSpec) : BankSourceStepSpec := by
  constructor
  · intro raw
    cases raw with
    | none => rfl
    | some i => cases i <;> rfl
  intro o b pc entry resume blocked stuck ready expose L link w ω η c R s hpc hsp hR hready hm hin hcoin
  dsimp only
  cases o with
  | data inst =>
    let n := (inst.block b).length
    let d := bankRun L ω c n
    let label := resume (pc+1)
    have hprefix : ∀ j < n, L[entry+j]? = (inst.block b)[j]? := by
      intro j hj
      have hh := link j (by change j < (inst.block b ++ [BankInstr.core (.jmp label)]).length; simp; change j < (inst.block b).length at hj; omega)
      exact hh.trans (List.getElem?_append_left hj)
    obtain ⟨hl,vs,hpos,hm',hf,hr,hinput,hout,hco,hpeak⟩ :=
      hdata inst b L entry hprefix w ω η c R s hpc hR hm
    have hj : L[d.cpu.pc]? = some (.core (.jmp label)) := by
      rw [show d.cpu.pc = entry+n from hpos]
      have hh := link n (by change n < (inst.block b ++ [BankInstr.core (.jmp label)]).length; simp [n])
      simpa [VirtualStep.block,n,label] using hh
    have hend : bankRun L ω c (n+1) = jumpState d label := (nextBank L ω c n).trans (jumpStep _ hj)
    have hstreams := dataStreams (η:=η) inst hR
    refine ⟨n+1,by omega,by change n ≤ 4 at hl; omega,?_⟩
    rw [hend]
    refine ⟨?_,hm',hf,hr,hinput,?_,?_,?_,?_⟩
    · simp [VirtualStep.exit,jumpState,vs,hsp,label]
    · change d.cpu.output = c.cpu.output at hout
      change d.cpu.output = _
      rw [hout,hstreams.2.1]
      cases expose <;> simp
    · simpa only [jumpState,hstreams.2.2,Nat.sub_self,Nat.add_zero] using hco
    · simpa [VirtualStep.isInput] using hstreams.1
    · intro t ht
      rcases Nat.lt_or_eq_of_le ht with ht|rfl
      · exact hpeak t (by omega)
      · rw [hend]
        exact hpeak n le_rfl
  | jump l =>
    have vs : step R η s = {s with pc:=l} := by simp [step,hR,VirtualStep.original]
    have l0 : L[entry+0]? = some (.core (.jmp (resume l))) := link 0 (by simp [VirtualStep.block])
    let c1 : BankConfig w := jumpState c (resume l)
    have r1 : bankRun L ω c 1 = c1 := by
      rw [show 1 = 0+1 from rfl, nextBank]
      change bankStep L ω c = _
      have li : L[c.cpu.pc]? = some (.core (.jmp (resume l))) := by
        change L[c.cpu.pc+0]? = _
        rw [hpc]
        exact l0
      exact jumpStep (resume l) li
    refine ⟨1,by decide,by decide,?_⟩
    rw [r1,vs]
    refine ⟨?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
    · simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
    · exact hm
    · exact fun _ _ _ => rfl
    · intro a ha
      have hn : a ≠ 0 := by omega
      simp [c1,jumpState,Config.assign,hn]
    · cases expose <;> simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
    · simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
    · simp [VirtualStep.isInput,Config.assign]
    · intro t ht
      interval_cases t
      · exact Nat.le_succ _
      · rw [r1]
        exact Nat.le_succ _
  | halt =>
    have vs : step R η s = s := by simp [step,hR,VirtualStep.original]
    have l0 : L[entry+0]? = some (.core (.jmp stuck)) := link 0 (by simp [VirtualStep.block])
    let c1 : BankConfig w := jumpState c stuck
    have r1 : bankRun L ω c 1 = c1 := by
      rw [show 1 = 0+1 from rfl, nextBank]
      change bankStep L ω c = _
      have li : L[c.cpu.pc]? = some (.core (.jmp stuck)) := by
        change L[c.cpu.pc+0]? = _
        rw [hpc]
        exact l0
      exact jumpStep stuck li
    refine ⟨1,by decide,by decide,?_⟩
    rw [r1,vs]
    refine ⟨?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
    · simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
    · exact hm
    · exact fun _ _ _ => rfl
    · intro a ha
      have hn : a ≠ 0 := by omega
      simp [c1,jumpState,Config.assign,hn]
    · cases expose <;> simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
    · simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
    · simp [VirtualStep.isInput,Config.assign]
    · intro t ht
      interval_cases t
      · exact Nat.le_succ _
      · rw [r1]
        exact Nat.le_succ _
  | outside =>
    have vs : step R η s = s := by simp [step,hR,VirtualStep.original]
    have l0 : L[entry+0]? = some (.core (.jmp stuck)) := link 0 (by simp [VirtualStep.block])
    let c1 : BankConfig w := jumpState c stuck
    have r1 : bankRun L ω c 1 = c1 := by
      rw [show 1 = 0+1 from rfl, nextBank]
      change bankStep L ω c = _
      have li : L[c.cpu.pc]? = some (.core (.jmp stuck)) := by
        change L[c.cpu.pc+0]? = _
        rw [hpc]
        exact l0
      exact jumpStep stuck li
    refine ⟨1,by decide,by decide,?_⟩
    rw [r1,vs]
    refine ⟨?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
    · simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
    · exact hm
    · exact fun _ _ _ => rfl
    · intro a ha
      have hn : a ≠ 0 := by omega
      simp [c1,jumpState,Config.assign,hn]
    · cases expose <;> simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
    · simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
    · simp [VirtualStep.isInput,Config.assign]
    · intro t ht
      interval_cases t
      · exact Nat.le_succ _
      · rw [r1]
        exact Nat.le_succ _
  | output i =>
    cases expose with
    | false =>
      have vs : step R η s = {s with pc:=s.pc+1,output:=s.output++[(s.mem i).toNat]} := by simp [step,hR,VirtualStep.original]
      have l0 : L[entry+0]? = some (.core (.jmp (resume (pc+1)))) := link 0 (by simp [VirtualStep.block])
      let c1 : BankConfig w := jumpState c (resume (pc+1))
      have r1 : bankRun L ω c 1 = c1 := by
        rw [show 1 = 0+1 from rfl, nextBank]
        change bankStep L ω c = _
        have li : L[c.cpu.pc]? = some (.core (.jmp (resume (pc+1)))) := by
          change L[c.cpu.pc+0]? = _
          rw [hpc]
          exact l0
        exact jumpStep (resume (pc+1)) li
      refine ⟨1,by decide,by decide,?_⟩
      rw [r1,vs]
      refine ⟨?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
      · simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
      · exact hm
      · exact fun _ _ _ => rfl
      · intro a ha
        have hn : a ≠ 0 := by omega
        simp [c1,jumpState,Config.assign,hn]
      · simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
      · simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
      · simp [VirtualStep.isInput,Config.assign]
      · intro t ht
        interval_cases t
        · exact Nat.le_succ _
        · rw [r1]
          exact Nat.le_succ _
    | true =>
      have vs : step R η s = {s with pc:=s.pc+1,output:=s.output++[(s.mem i).toNat]} := by simp [step,hR,VirtualStep.original]
      have l0 : L[entry+0]? = some (.fetch b (.lit i) 0) := link 0 (by simp [VirtualStep.block])
      let c1 : BankConfig w := {c with cpu:=c.cpu.assign 0 (c.cells (b,i))}
      have r1 : bankRun L ω c 1 = c1 := by
        rw [show 1 = 0+1 from rfl, nextBank]
        change bankStep L ω c = _
        have li : L[c.cpu.pc]? = some (.fetch b (.lit i) 0) := by
          change L[c.cpu.pc+0]? = _
          rw [hpc]
          exact l0
        simp [bankStep,li,step,List.getElem?_map,BankInstr.coreOpcode,BankKey.eval,c1]
      have l1 : L[entry+1]? = some (.core (.write 0)) := link 1 (by simp [VirtualStep.block])
      let c2 : BankConfig w := {c1 with cpu:={c1.cpu with pc:=c1.cpu.pc+1,output:=c1.cpu.output++[(c1.cpu.mem 0).toNat]}}
      have r2 : bankRun L ω c 2 = c2 := by
        rw [show 2 = 1+1 from rfl, nextBank, r1]
        have li : L[c1.cpu.pc]? = some (.core (.write 0)) := by
          change L[c.cpu.pc+1]? = _
          rw [hpc]
          exact l1
        simp [bankStep,li,step,List.getElem?_map,BankInstr.coreOpcode,BankKey.eval,c2]
      have l2 : L[entry+2]? = some (.core (.jmp (resume (pc+1)))) := link 2 (by simp [VirtualStep.block])
      let c3 : BankConfig w := jumpState c2 (resume (pc+1))
      have r3 : bankRun L ω c 3 = c3 := by
        rw [show 3 = 2+1 from rfl, nextBank, r2]
        have li : L[c2.cpu.pc]? = some (.core (.jmp (resume (pc+1)))) := by
          change L[c.cpu.pc+2]? = _
          rw [hpc]
          exact l2
        exact jumpStep (resume (pc+1)) li
      refine ⟨3,by decide,by decide,?_⟩
      rw [r3,vs]
      refine ⟨?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
      · simp [c3, c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
      · exact hm
      · exact fun _ _ _ => rfl
      · intro a ha
        have hn : a ≠ 0 := by omega
        simp [c3, c2, c1,jumpState,Config.assign,hn]
      · simp [c3, c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
      · simp [c3, c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm]
      · simp [VirtualStep.isInput,Config.assign]
      · intro t ht
        interval_cases t
        · exact Nat.le_succ _
        · rw [r1]
          exact Nat.le_succ _
        · rw [r2]
          exact Nat.le_succ _
        · rw [r3]
          exact Nat.le_succ _
  | input i =>
    cases hx : s.input with
    | nil =>
      have hrdy : ready = false := by simpa [hx] using hready
      clear hready
      subst ready
      have vs : step R η s = s := by simp [step,hR,VirtualStep.original,hx]
      have l0 : L[entry+0]? = some (.core (.jmp blocked)) := link 0 (by simp [VirtualStep.block])
      let c1 : BankConfig w := jumpState c blocked
      have r1 : bankRun L ω c 1 = c1 := by
        rw [show 1 = 0+1 from rfl, nextBank]
        change bankStep L ω c = _
        have li : L[c.cpu.pc]? = some (.core (.jmp blocked)) := by
          change L[c.cpu.pc+0]? = _
          rw [hpc]
          exact l0
        exact jumpStep blocked li
      refine ⟨1,by decide,by decide,?_⟩
      rw [r1,vs]
      refine ⟨?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
      · simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hx]
      · exact hm
      · exact fun _ _ _ => rfl
      · intro a ha
        have hn : a ≠ 0 := by omega
        simp [c1,jumpState,Config.assign,hn]
      · cases expose <;> simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hx]
      · simp [c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hx]
      · simp [VirtualStep.isInput,Config.assign,hx]
      · intro t ht
        interval_cases t
        · exact Nat.le_succ _
        · rw [r1]
          exact Nat.le_succ _
    | cons x xs =>
      have hrdy : ready = true := by simpa [hx] using hready
      clear hready
      subst ready
      have word := hin i x xs rfl hx
      have vs : step R η s = {s.assign i (BitVec.ofNat w x) with input:=xs} := by simp [step,hR,VirtualStep.original,hx]
      have l0 : L[entry+0]? = some (.put b (.lit i) 1) := link 0 (by simp [VirtualStep.block])
      let c1 : BankConfig w := ⟨{c.cpu with pc:=c.cpu.pc+1},c.cells.update (b,i) (c.cpu.mem 1)⟩
      have r1 : bankRun L ω c 1 = c1 := by
        rw [show 1 = 0+1 from rfl, nextBank]
        change bankStep L ω c = _
        have li : L[c.cpu.pc]? = some (.put b (.lit i) 1) := by
          change L[c.cpu.pc+0]? = _
          rw [hpc]
          exact l0
        simp [bankStep,li,step,List.getElem?_map,BankInstr.coreOpcode,BankKey.eval,c1]
      have l1 : L[entry+1]? = some (.core (.jmp (resume (pc+1)))) := link 1 (by simp [VirtualStep.block])
      let c2 : BankConfig w := jumpState c1 (resume (pc+1))
      have r2 : bankRun L ω c 2 = c2 := by
        rw [show 2 = 1+1 from rfl, nextBank, r1]
        have li : L[c1.cpu.pc]? = some (.core (.jmp (resume (pc+1)))) := by
          change L[c.cpu.pc+1]? = _
          rw [hpc]
          exact l1
        exact jumpStep (resume (pc+1)) li
      refine ⟨2,by decide,by decide,?_⟩
      rw [r2,vs]
      refine ⟨?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
      · simp [c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hx,word]
      · intro a
        simpa [c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hx,word] using bankWrite c.cells s.mem b i (BitVec.ofNat w x) hm a
      · intro b' hb a
        simpa [c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hx,word] using bankFrame c.cells b i (BitVec.ofNat w x) b' hb a
      · intro a ha
        have hn : a ≠ 0 := by omega
        simp [c2, c1,jumpState,Config.assign,hn]
      · cases expose <;> simp [c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hx,word]
      · simp [c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hx,word]
      · simp [VirtualStep.isInput,Config.assign,hx]
      · intro t ht
        interval_cases t
        · exact Nat.le_succ _
        · rw [r1]
          exact bankSpace _ _ _
        · rw [r2]
          exact bankSpace _ _ _
  | coin i =>
    have word := hcoin i rfl
    have vs : step R η s = {s.assign i (η s.coinPos) with coinPos:=s.coinPos+1} := by simp [step,hR,VirtualStep.original]
    have l0 : L[entry+0]? = some (.core (.coin 0)) := link 0 (by simp [VirtualStep.block])
    let c1 : BankConfig w := {c with cpu:={c.cpu.assign 0 (ω c.cpu.coinPos) with coinPos:=c.cpu.coinPos+1}}
    have r1 : bankRun L ω c 1 = c1 := by
      rw [show 1 = 0+1 from rfl, nextBank]
      change bankStep L ω c = _
      have li : L[c.cpu.pc]? = some (.core (.coin 0)) := by
        change L[c.cpu.pc+0]? = _
        rw [hpc]
        exact l0
      simp [bankStep,li,step,List.getElem?_map,BankInstr.coreOpcode,BankKey.eval,c1]
    have l1 : L[entry+1]? = some (.put b (.lit i) 0) := link 1 (by simp [VirtualStep.block])
    let c2 : BankConfig w := ⟨{c1.cpu with pc:=c1.cpu.pc+1},c1.cells.update (b,i) (c1.cpu.mem 0)⟩
    have r2 : bankRun L ω c 2 = c2 := by
      rw [show 2 = 1+1 from rfl, nextBank, r1]
      have li : L[c1.cpu.pc]? = some (.put b (.lit i) 0) := by
        change L[c.cpu.pc+1]? = _
        rw [hpc]
        exact l1
      simp [bankStep,li,step,List.getElem?_map,BankInstr.coreOpcode,BankKey.eval,c2]
    have l2 : L[entry+2]? = some (.core (.jmp (resume (pc+1)))) := link 2 (by simp [VirtualStep.block])
    let c3 : BankConfig w := jumpState c2 (resume (pc+1))
    have r3 : bankRun L ω c 3 = c3 := by
      rw [show 3 = 2+1 from rfl, nextBank, r2]
      have li : L[c2.cpu.pc]? = some (.core (.jmp (resume (pc+1)))) := by
        change L[c.cpu.pc+2]? = _
        rw [hpc]
        exact l2
      exact jumpStep (resume (pc+1)) li
    refine ⟨3,by decide,by decide,?_⟩
    rw [r3,vs]
    refine ⟨?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
    · simp [c3, c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,word]
    · intro a
      simpa [c3, c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,word] using bankWrite c.cells s.mem b i (η s.coinPos) hm a
    · intro b' hb a
      simpa [c3, c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,word] using bankFrame c.cells b i (η s.coinPos) b' hb a
    · intro a ha
      have hn : a ≠ 0 := by omega
      simp [c3, c2, c1,jumpState,Config.assign,hn]
    · cases expose <;> simp [c3, c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,word]
    · simp [c3, c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,word]
    · simp [VirtualStep.isInput,Config.assign]
    · intro t ht
      interval_cases t
      · exact Nat.le_succ _
      · rw [r1]
        exact Nat.le_succ _
      · rw [r2]
        exact bankSpace _ _ _
      · rw [r3]
        exact bankSpace _ _ _
  | branch i l =>
    cases hs : (s.mem i).msb with
    | false =>
      have vs : step R η s = {s with pc:=s.pc+1} := by simp [step,hR,VirtualStep.original,hs]
      have l0 : L[entry+0]? = some (.fetch b (.lit i) 0) := link 0 (by simp [VirtualStep.block])
      let c1 : BankConfig w := {c with cpu:=c.cpu.assign 0 (c.cells (b,i))}
      have r1 : bankRun L ω c 1 = c1 := by
        rw [show 1 = 0+1 from rfl, nextBank]
        change bankStep L ω c = _
        have li : L[c.cpu.pc]? = some (.fetch b (.lit i) 0) := by
          change L[c.cpu.pc+0]? = _
          rw [hpc]
          exact l0
        simp [bankStep,li,step,List.getElem?_map,BankInstr.coreOpcode,BankKey.eval,c1]
      have l1 : L[entry+1]? = some (.core (.bltz 0 (resume l))) := link 1 (by simp [VirtualStep.block])
      let c2 : BankConfig w := jumpState c1 (c1.cpu.pc+1)
      have r2 : bankRun L ω c 2 = c2 := by
        rw [show 2 = 1+1 from rfl, nextBank, r1]
        have li : L[c1.cpu.pc]? = some (.core (.bltz 0 (resume l))) := by
          change L[c.cpu.pc+1]? = _
          rw [hpc]
          exact l1
        have hb : (c1.cpu.mem 0).msb = false := by simpa [c1,Config.assign,hm] using hs
        simp [bankStep,li,step,List.getElem?_map,BankInstr.coreOpcode,hb,c2,jumpState]
      have l2 : L[entry+2]? = some (.core (.jmp (resume (pc+1)))) := link 2 (by simp [VirtualStep.block])
      let c3 : BankConfig w := jumpState c2 (resume (pc+1))
      have r3 : bankRun L ω c 3 = c3 := by
        rw [show 3 = 2+1 from rfl, nextBank, r2]
        have li : L[c2.cpu.pc]? = some (.core (.jmp (resume (pc+1)))) := by
          change L[c.cpu.pc+2]? = _
          rw [hpc]
          exact l2
        exact jumpStep (resume (pc+1)) li
      refine ⟨3,by decide,by decide,?_⟩
      rw [r3,vs]
      refine ⟨?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
      · simp [c3, c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hs]
      · exact hm
      · exact fun _ _ _ => rfl
      · intro a ha
        have hn : a ≠ 0 := by omega
        simp [c3, c2, c1,jumpState,Config.assign,hn]
      · cases expose <;> simp [c3, c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hs]
      · simp [c3, c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hs]
      · simp [VirtualStep.isInput,Config.assign,hs]
      · intro t ht
        interval_cases t
        · exact Nat.le_succ _
        · rw [r1]
          exact Nat.le_succ _
        · rw [r2]
          exact Nat.le_succ _
        · rw [r3]
          exact Nat.le_succ _
    | true =>
      have vs : step R η s = {s with pc:=l} := by simp [step,hR,VirtualStep.original,hs]
      have l0 : L[entry+0]? = some (.fetch b (.lit i) 0) := link 0 (by simp [VirtualStep.block])
      let c1 : BankConfig w := {c with cpu:=c.cpu.assign 0 (c.cells (b,i))}
      have r1 : bankRun L ω c 1 = c1 := by
        rw [show 1 = 0+1 from rfl, nextBank]
        change bankStep L ω c = _
        have li : L[c.cpu.pc]? = some (.fetch b (.lit i) 0) := by
          change L[c.cpu.pc+0]? = _
          rw [hpc]
          exact l0
        simp [bankStep,li,step,List.getElem?_map,BankInstr.coreOpcode,BankKey.eval,c1]
      have l1 : L[entry+1]? = some (.core (.bltz 0 (resume l))) := link 1 (by simp [VirtualStep.block])
      let c2 : BankConfig w := jumpState c1 (resume l)
      have r2 : bankRun L ω c 2 = c2 := by
        rw [show 2 = 1+1 from rfl, nextBank, r1]
        have li : L[c1.cpu.pc]? = some (.core (.bltz 0 (resume l))) := by
          change L[c.cpu.pc+1]? = _
          rw [hpc]
          exact l1
        have hb : (c1.cpu.mem 0).msb = true := by simpa [c1,Config.assign,hm] using hs
        simp [bankStep,li,step,List.getElem?_map,BankInstr.coreOpcode,hb,c2,jumpState]
      refine ⟨2,by decide,by decide,?_⟩
      rw [r2,vs]
      refine ⟨?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
      · simp [c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hs]
      · exact hm
      · exact fun _ _ _ => rfl
      · intro a ha
        have hn : a ≠ 0 := by omega
        simp [c2, c1,jumpState,Config.assign,hn]
      · cases expose <;> simp [c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hs]
      · simp [c2, c1,jumpState,Config.assign,VirtualStep.exit,hsp,hm,hs]
      · simp [VirtualStep.isInput,Config.assign,hs]
      · intro t ht
        interval_cases t
        · exact Nat.le_succ _
        · rw [r1]
          exact Nat.le_succ _
        · rw [r2]
          exact Nat.le_succ _

private theorem blockDirect (o : VirtualStep) (b pc : ℕ) (resume : ℕ → ℕ) (blocked stuck : ℕ)
    (ready expose : Bool) : (o.block b pc resume blocked stuck ready expose).direct := by
  intro i j
  cases o with
  | data inst =>
    cases inst with
    | one _ | store _ _ | load _ _ => simp [VirtualStep.block,BankDataOp.block]
    | binary op _ _ _ => cases op <;> simp [VirtualStep.block,BankDataOp.block,BankALU.code]
  | input _ => cases ready <;> simp [VirtualStep.block]
  | output _ => cases expose <;> simp [VirtualStep.block]
  | branch _ _ | jump _ | coin _ | halt | outside => simp [VirtualStep.block]

private theorem directAppend {A B : BankProgram} (hA : A.direct) (hB : B.direct) : (A++B).direct := by
  intro i j
  obtain ⟨hl,hs⟩ := hA i j
  obtain ⟨hl',hs'⟩ := hB i j
  simp [hl,hs,hl',hs']

private theorem imageCorrect : BankSourceImageSpec := by
  intro R start b resume blocked stuck ready expose
  dsimp only
  induction R generalizing start with
  | nil =>
    refine ⟨?_,?_⟩
    · intro i j; simp [sourceImage]
    · intro p
      cases p <;> simp [sourceOffset,sourceImage,VirtualStep.decode,VirtualStep.block]
  | cons op rest ih =>
    let cur := (VirtualStep.decode (some op)).block b start resume blocked stuck ready expose
    let tail := sourceImage b resume blocked stuck ready expose (start+1) rest
    obtain ⟨hdir,hlk⟩ := ih (start+1)
    refine ⟨directAppend (blockDirect (VirtualStep.decode (some op)) b start resume blocked stuck ready expose) hdir,?_⟩
    intro p
    cases p with
    | zero =>
      change 0+cur.length ≤ (cur++tail).length ∧ ∀ i<cur.length, (cur++tail)[0+i]? = cur[i]?
      simp only [Nat.zero_add,List.length_append,Nat.le_add_right,true_and]
      intro i hi
      exact List.getElem?_append_left hi
    | succ p =>
      let off := sourceOffset b resume blocked stuck ready expose (start+1) rest p
      let code := (VirtualStep.decode rest[p]?).block b (start+1+p) resume blocked stuck ready expose
      have hh : off+code.length ≤ tail.length ∧ ∀ i<code.length, tail[off+i]? = code[i]? := hlk p
      have hadd : start+(p+1)=start+1+p := by omega
      simp only [List.getElem?_cons_succ,hadd]
      change cur.length+off+code.length ≤ (cur++tail).length ∧
        ∀ i<code.length, (cur++tail)[cur.length+off+i]? = code[i]?
      refine ⟨by simp only [List.length_append]; omega,?_⟩
      intro i hi
      rw [List.getElem?_append_right (by omega : cur.length ≤ cur.length+off+i)]
      simpa only [show cur.length+off+i-cur.length=off+i from by omega] using hh.2 i hi

theorem solution (hdata : BankDataBlockSpec) : BankSourceStepSpec ∧ BankSourceImageSpec :=
  ⟨actualStep hdata,imageCorrect⟩
