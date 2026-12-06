-- Prove2me | solution 1 for ssc_d1_machine_original_entry
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:03.719209+00:00
-- url     : https://prove2.me/submissions/ae8e3b36-5e52-417a-a861-1046c5cddb3b

import Definitions.hex_7c.hex_8d.Def_SscOriginalFetch
import Theorems.hex_7d.hex_5f.Thm_ssc_d1_leaf_ports
import Theorems.hex_9e.hex_65.Thm_ssc_tm_workflow_native

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

private theorem assembled {n d k} (I : Input) (v : Vertex I) (ports : List (Fin n)) (x : Fin n→Bool)
    (tail : List Bool) (s : Store 16) (input : s 0=VertexRecord.withPorts ports (OriginalFetch.tag I d k v)++tail)
    (net : s 1=NativeStack.bodyBits (encode I)) (assign : s 11=List.ofFn x) :
    let a := OriginalFetch.prepare.proc.result s
    a 0=tail ∧ a 10=[] ∧ a 3=NativeStack.bodyBits (query I v (ports.map x)) := by
  let w := s ∘ OriginalFetch.inputs
  let t := OriginalFetch.gather.proc.result s
  have local_ := ssc_d1_leaf_ports (OriginalFetch.tag I d k v) ports x tail w input assign
  have at_ (j : Fin 8) : t (OriginalFetch.inputs j)=PortGather.program.proc.result w j := Allocation.atPort _ _ _ _
  have src : t 0=(OriginalFetch.tag I d k v).write++tail := (at_ 0).trans local_.1
  have args : t 2=ports.map x := (at_ 2).trans local_.2
  have networkWord : t 1=NativeStack.bodyBits (encode I) := (OriginalFetch.gather.frame 1 (by decide) s).trans net
  cases v with
  | inl i =>
    have tag : t 0=false::false::(TapeCodec.natural.write i.val++tail) := by simpa [OriginalFetch.tag,VertexRecord.write] using src
    simpa [OriginalFetch.prepare,Block.seq,t,query,bit,List.append_assoc] using
      OriginalQuery.run t (encode I) false i.val (ports.map x) tail tag networkWord args
  | inr i =>
    have tag : t 0=false::true::(TapeCodec.natural.write i.val++tail) := by simpa [OriginalFetch.tag,VertexRecord.write] using src
    simpa [OriginalFetch.prepare,Block.seq,t,query,bit,List.append_assoc] using
      OriginalQuery.run t (encode I) true i.val (ports.map x) tail tag networkWord args

/-- Fetch an original vertex inside a recursive graph. The source ports and vertex tag
are consumed, all query construction is executed, and the supplied entry TM returns
its coefficient record while the caller retains the remaining vertices and assignment. -/
theorem solution {q : ℕ} (M : Machine q) : ∃ D : ℕ,
    ∀ {n d k A b : ℕ} (I : Input) (entry : Entry I) (eval : Evaluates M A b I entry)
      (v : Vertex I) (port : List (Fin n)) (x : Fin n→Bool) (tail : List Bool) (s : Store 16) (B : ℕ),
    let size := I.s+(encode I).length+2
    let peak := 19*(B^D+B+1)+B^D+8*size^b+12
    2≤B → Fits s B → port.length=(ports I v).length →
    s 0=VertexRecord.withPorts port (OriginalFetch.tag I d k v)++tail →
    s 1=NativeStack.bodyBits (encode I) → s 11=List.ofFn x →
    ∃ (vtime steps : ℕ) (out : Store 16), (vtime:ℝ)≤(size:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ)) ∧
      steps≤B^D+4*vtime+7*size^b+13 ∧
      (OriginalFetch.routine M).Returns peak (ListRegisterProgram.wordStore s) steps
        (ListRegisterProgram.wordStore out) ∧
      out 0=tail ∧ out 1=s 1 ∧ out 11=s 11 ∧ out 3=record I (entry v (port.map x)) := by
  obtain ⟨p,hp⟩ := OriginalFetch.polynomial
  obtain ⟨D,hd⟩ := p.power
  refine ⟨D,?_⟩
  intro n d k A b I entry eval v port x tail s B
  dsimp only
  intro size fits arity src net input
  let a := OriginalFetch.prepare.proc.result s
  let extent := I.s+(encode I).length+2
  let peak := 19*(B^D+B+1)+B^D+8*extent^b+12
  have ⟨tape,left,qword⟩ := assembled I v port x tail s src net input
  have h := hp B s size fits
  have small : Fits a (B^D) := fits_mono h.2 (hd B size)
  have price : OriginalFetch.prepare.proc.bound s≤B^D := h.1.trans (hd B size)
  have initSize := packedSize s fits
  have afterSize := packedSize a small
  obtain ⟨u,hu,prep⟩ := wordReturns OriginalFetch.prepare.proc s (B:=peak) (by dsimp [peak]; omega)
  obtain ⟨vtime,exec,time⟩ := eval v (port.map x) (by simp [arity])
  obtain ⟨bits,answer,z,hz,called⟩ := ssc_tm_workflow_native OriginalQuery.nativePorts M a (query I v (port.map x))
    (fun out=>out=record I (entry v (port.map x))) (t:=vtime) (S:=extent^b) left qword exec (B:=peak) (by dsimp [peak]; omega)
  let out := Function.update a (3:Fin 16) bits
  have trace : Execution (OriginalFetch.parts M) OriginalFetch.route peak false (ListRegisterProgram.wordStore s) (u+1+(z+1))
      (ListRegisterProgram.wordStore out) := .next prep rfl (.finish called rfl)
  refine ⟨vtime,u+1+(z+1),out,time,by change u+1+(z+1)≤B^D+4*vtime+7*extent^b+13; omega,⟨none,rfl,trace.run⟩,?_,?_,?_,?_⟩
  · simpa (disch := decide) [out,Function.update_of_ne] using tape
  · simpa (disch := decide) [out,Function.update_of_ne,a] using OriginalFetch.keepsNetwork s
  · simpa (disch := decide) [out,Function.update_of_ne,a] using OriginalFetch.keepsAssignment s
  · simpa [out] using answer
