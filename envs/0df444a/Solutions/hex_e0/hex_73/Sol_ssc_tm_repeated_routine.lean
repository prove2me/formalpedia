-- Prove2me | solution 1 for ssc_tm_repeated_routine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:45.602511+00:00
-- url     : https://prove2.me/submissions/9efd5608-52d2-4f6d-b5e8-498c791d039b

import Definitions.hex_bb.hex_aa.Def_SscRepeatedProgram
import Theorems.hex_3d.hex_3d.Thm_ssc_tm_stack_execute

open Ssc Ssc.WordCode Ssc.StackCode OAI.Algorithms.SubexponentialSAT

private abbrev loopBody {v} (p : Proc v) := StructuredCalls.compiled p.code (0 : Fin (v+3)) 0

private abbrev loopEntry {v} (p : Proc v) : BitControl.Control 2 (StructuredCalls.size p.code+1) :=
  (some (loopBody p).entry, fun _ => false)

private abbrev loopProgram {v} (p : Proc v) (test : Fin v) :=
  repeatTable (BitControl.table (loopBody p)) (loopEntry p) (ListRegisterProgram.port test)

private theorem oneRound {v B H} (p : Proc v) (test : Fin v) (s : Store v)
    (fits : Resources.Fits s B) (time : p.bound s≤H) :
    let peak := (v+3)*(B+1)+H+1
    let data := ListRegisterProgram.wordStore s
    let next := ListRegisterProgram.wordStore (p.result s)
    ∃ t≤H+2, Run (loopProgram p test) peak (some (loopEntry p),data) t
      (if (p.result s test).isEmpty then none else some (loopEntry p),next) := by
  dsimp only
  let peak := (v+3)*(B+1)+H+1
  let P := loopBody p
  let start := loopEntry p
  let data := ListRegisterProgram.wordStore s
  let next := ListRegisterProgram.wordStore (p.result s)
  obtain ⟨t,ht,r,e⟩ := p.run s (fun _ => false)
  have tr := StructuredCalls.compiled_halt_trace e (0 : Fin (v+3)) 0
  have bound : (pack data).length+(t+1)≤peak := by
    have fit := packedSize s fits
    dsimp [data,peak]; omega
  let finish : BitControl.Control 2 (StructuredCalls.size p.code+1) := (none,r)
  have base : Run (BitControl.table P) peak (start,data) (t+1) (finish,next) :=
    BitControl.tracePolynomial P tr bound
  have inner := embedRun start (ListRegisterProgram.port test) base
  have check := repeatTest (BitControl.table P) start finish (ListRegisterProgram.port test) next rfl
  have flag : next (ListRegisterProgram.port test)=p.result s test := ListRegisterProgram.wordStore_port _ _
  rw [flag] at check
  have live := base.endSize
  have last : Run (loopProgram p test) peak (some finish,next) 1
        (if (p.result s test).isEmpty then none else some start,next) :=
    .next live check (.stop _ live)
  exact ⟨(t+1)+1,by omega,inner.concatenate last⟩

private theorem allRounds {v B H} (p : Proc v) (test : Fin v) {s out : Store v} {count}
    (rounds : Rounds p test B H s count out) :
    let peak := (v+3)*(B+1)+H+1
    ∃ t≤(H+2)*count, Run (loopProgram p test) peak
      (some (loopEntry p),ListRegisterProgram.wordStore s) t (none,ListRegisterProgram.wordStore out) := by
  dsimp only
  induction rounds with
  | finish size time h =>
    obtain ⟨t,ht,one⟩ := oneRound p test _ size time
    simp only [h,List.isEmpty_nil,if_true] at one
    exact ⟨t,by simpa using ht,one⟩
  | @more s n out size time h tail ih =>
    obtain ⟨a,ha,first⟩ := oneRound p test s size time
    have ne : (p.result s test).isEmpty=false := by simpa using h
    simp only [ne,Bool.false_eq_true,if_false] at first
    obtain ⟨b,hb,last⟩ := ih
    exact ⟨a+b,by rw [Nat.mul_succ]; omega,first.concatenate last⟩

/-- Running repeated polynomial-work updates need not put a bound on the number of rounds
in the tape-space estimate. Each intermediate instruction of each update is accounted for. -/
theorem solution {k : ℕ} (p : Proc (k+1)) (test : Fin (k+1)) :
    ∃ (q : ℕ) (M : Machine q), ∀ (word : List Symbol) (B H count : ℕ) (out : Store (k+1)),
      Symbol.blank∉word → Rounds p test B H (initialBanks k word) count out →
      let n := word.length
      let peak := (k+4)*(B+1)+H+1
      ∃ t≤3*n*(n+1)+8*n+3*(k+3)+8+8*(peak+1)*((H+2)*count),
        HaltsUsing M word (fun bits => bits=out 0) t (2*n+peak+3) := by
  let P := loopProgram p test
  let start := some (loopEntry p)
  refine ⟨_,compile P start,?_⟩
  intro word B H count out clean rounds
  dsimp only
  obtain ⟨t,ht,tr⟩ := allRounds p test rounds
  rw [rawStore] at tr
  obtain ⟨steps,time,halt⟩ := ssc_tm_stack_execute P start none word (ListRegisterProgram.wordStore out) clean rfl tr
  have zero_ : ListRegisterProgram.wordStore out 0 = out 0 := ListRegisterProgram.wordStore_port _ 0
  refine ⟨steps,time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _),?_⟩
  simpa only [zero_] using halt
