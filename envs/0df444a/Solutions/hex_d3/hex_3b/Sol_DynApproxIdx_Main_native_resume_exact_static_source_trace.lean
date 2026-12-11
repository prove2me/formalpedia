-- Prove2me | solution 1 for DynApproxIdx.Main.native_resume_exact_static_source_trace
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:53:37.64321+00:00
-- url     : https://prove2.me/submissions/5dc43291-8aa6-4feb-afa3-676c2346b0e0

import Definitions.hex_48.hex_73.Def_DynApproxIdx_Main_NativeBuildSourceTrace

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeBuildSourceTrace DynApproxIdx.Main.NativeSharedBuildStep
open DynApproxIdx.Main.NativeRunBuildQuantum (Trace Hop Stable)
open DynApproxIdx.Main.NativeSavedWordFrame (slot)

private def instruction : NativeSharedBuildStep.Op → Instr
  | .one d=>.one d
  | .copy d r=>.bor d r r
  | .arithmetic kind d x y=>(kind.prim d x y).instr
  | .load d p=>.load d p
  | .store p r=>.store p r
  | .branch r j=>.bltz r j
  | .jump j=>.jmp j

private theorem fromDecode {ins : Instr} {o : NativeSharedBuildStep.Op} (h : decode ins=some o) :
    instruction o=ins := by
  cases ins <;> simp [decode] at h
  all_goals try (subst o;rfl)
  rcases h with ⟨rfl,rfl⟩
  rfl

private theorem extendMemory {w : ℕ} {f j : ℕ} {x : BitVec w} {u : State w} {c : Config w}
    (mem : ∀i,visible f i → c.mem i=image f u i) :
    ∀i,visible f i → (c.assign j x).mem i=update (image f u) (some (j,x)) i := by
  intro i known
  change Function.update c.mem j x i=Function.update (image f u) j x i
  by_cases same : i=j
  · subst i;simp
  · rw [Function.update_of_ne same,Function.update_of_ne same,mem i known]

private theorem execute {w f : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) (u : State w)
    (o : NativeSharedBuildStep.Op) (op : P[c.pc]?=some (instruction o))
    (memory : ∀i,visible f i → c.mem i=image f u i)
    (registers : ∀i∈o.regs,i<128) (access : ∀r,o.indirect=some r → accessible f (image f u r).toNat) :
    let d:=step P η c
    d.pc=o.destination f u c.pc ∧ (∀i,visible f i → d.mem i=update (image f u) (o.writes f u) i) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
  intro d
  have reg (i : ℕ) (h : i∈o.regs) : c.mem i=image f u i := memory i (.inl (registers i h))
  cases o with
  | one j =>
    have stepAt : d=c.assign j 1 := by simp [d,step,op,instruction]
    rw [stepAt]
    exact ⟨rfl,extendMemory memory,rfl,rfl,rfl⟩
  | copy j i =>
    have value := reg i (by simp [NativeSharedBuildStep.Op.regs])
    have stepAt : d=c.assign j (image f u i) := by simp [d,step,op,instruction,value]
    rw [stepAt]
    exact ⟨rfl,extendMemory memory,rfl,rfl,rfl⟩
  | arithmetic kind j x y =>
    have vx := reg x (by simp [NativeSharedBuildStep.Op.regs])
    have vy := reg y (by simp [NativeSharedBuildStep.Op.regs])
    have stepAt : d=c.assign j (kind.word (image f u x) (image f u y)) := by
      cases kind <;> simp [d,step,op,instruction,Arithmetic.prim,Prim.instr,Arithmetic.word,vx,vy]
    rw [stepAt]
    exact ⟨rfl,extendMemory memory,rfl,rfl,rfl⟩
  | load j i =>
    have ptr := reg i (by simp [NativeSharedBuildStep.Op.regs])
    have val := memory (image f u i).toNat (.inr (access i rfl))
    have stepAt : d=c.assign j (image f u (image f u i).toNat) := by simp [d,step,op,instruction,ptr,val]
    rw [stepAt]
    exact ⟨rfl,extendMemory memory,rfl,rfl,rfl⟩
  | store i r =>
    have ptr := reg i (by simp [NativeSharedBuildStep.Op.regs])
    have val := reg r (by simp [NativeSharedBuildStep.Op.regs])
    have stepAt : d=c.assign (image f u i).toNat (image f u r) := by simp [d,step,op,instruction,ptr,val]
    rw [stepAt]
    exact ⟨rfl,extendMemory memory,rfl,rfl,rfl⟩
  | branch r j =>
    have v := reg r (by simp [NativeSharedBuildStep.Op.regs])
    cases bit : (image f u r).msb
    · have stepAt : d={c with pc:=c.pc+1} := by simp [d,step,op,instruction,v,bit]
      rw [stepAt]
      exact ⟨by simp [NativeSharedBuildStep.Op.destination,bit],memory,rfl,rfl,rfl⟩
    · have stepAt : d={c with pc:=j} := by simp [d,step,op,instruction,v,bit]
      rw [stepAt]
      exact ⟨by simp [NativeSharedBuildStep.Op.destination,bit],memory,rfl,rfl,rfl⟩
  | jump j =>
    have stepAt : d={c with pc:=j} := by simp [d,step,op,instruction]
    rw [stepAt]
    exact ⟨rfl,memory,rfl,rfl,rfl⟩

private theorem consecutive {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl

theorem solution : NativeBuildSourceTrace.Spec := by
  intro w f n P ops η u d s floor installed trace rep
  induction trace generalizing s with
  | @zero u d same =>
    have pc := congrArg BitVec.toNat (same.2.2 f (.inr floor))
    have mem (i : ℕ) : image f d i=image f u i := by
      unfold image
      apply same.2.2
      right
      unfold mapped slot
      split <;> omega
    exact ⟨⟨pc.trans rep.1,fun i hi=>(rep.2 i hi).trans (mem i).symm⟩,rfl,rfl,rfl⟩
  | @more u v d n hop tail ih =>
    obtain ⟨o,fetch,regs,heaps,next,changes,_,_⟩:=hop
    have pc := rep.1
    change (u.mem f).toNat=s.pc at pc
    rw [pc] at fetch next
    obtain ⟨op,present,decoded⟩:=installed s.pc o fetch
    have h : P[s.pc]?=some (instruction o) := by rw [fromDecode decoded];exact present
    obtain ⟨result,memory,inp,out,coin⟩:=execute P η s u o h rep.2 regs heaps
    have mid : Represents f v (step P η s) := ⟨next.trans result.symm,fun i good=>(memory i good).trans (changes i good).symm⟩
    obtain ⟨rel,di,doo,coins⟩:=ih (step P η s) mid
    rw [Nat.add_comm n 1,consecutive]
    exact ⟨rel,di.trans inp,doo.trans out,coins.trans coin⟩
