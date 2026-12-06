-- Prove2me | solution 1 for ssc_tm_word_routine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:04.487795+00:00
-- url     : https://prove2.me/submissions/3fbf04f8-1b90-4212-9036-ec4dc1fadf1d

import Definitions.hex_bd.hex_c3.Def_SscWordCode
import Theorems.hex_3d.hex_3d.Thm_ssc_tm_stack_execute

open Ssc Ssc.WordCode Ssc.StackCode OAI.Algorithms.SubexponentialSAT

private theorem firstOnly {k : ℕ} (input : List Symbol) (i : Fin (k+1)) :
    initialBanks k input i = if i=0 then input.flatMap symbolBits else [] := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [initialBanks]

private theorem raw {k : ℕ} (word : List Symbol) :
    ListRegisterProgram.wordStore (initialBanks k word) = initialBanks (k+3) word := by
  funext i
  refine Fin.addCases (m:=k+1) (n:=3) ?_ ?_ i
  · intro j
    change ListRegisterProgram.wordStore (initialBanks k word) (ListRegisterProgram.port j)=_
    rw [ListRegisterProgram.wordStore_port,firstOnly,firstOnly]
    by_cases eq : j=0
    · subst j; simp [Fin.ext_iff]
    · have ne : (Fin.castAdd 3 j : Fin (k+3+1)) ≠ 0 := by
        intro h
        apply eq
        apply Fin.ext
        simpa using congrArg (fun z : Fin (k+3+1) => z.val) h
      simp [ne,eq]
  · intro j
    change ListRegisterProgram.wordStore (initialBanks k word) (ListRegisterProgram.temp (k+1) j)=_
    rw [ListRegisterProgram.wordStore_temp,firstOnly]
    have ne : (Fin.natAdd (k+1) j : Fin (k+3+1)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    simp [ne]

theorem solution {k : ℕ} (routine : Proc (k+1)) :
    ∃ (q : ℕ) (M : Machine q), ∀ word : List Symbol, Symbol.blank∉word →
      let s := initialBanks k word
      let n := word.length
      let T := routine.bound s+1
      let B := 2*n+(k+4)+T
      ∃ t ≤ 3*n*(n+1)+8*n+3*(k+3)+8+8*(B+1)*T,
        HaltsUsing M word (fun out => out = routine.result s 0) t (2*n+B+3) := by
  let c := routine.code
  let p := StructuredCalls.compiled c 0 0
  let start : Ssc.BitControl.Control 2 _ := (some p.entry, fun _ => false)
  refine ⟨_,compile (Ssc.BitControl.table p) start,?_⟩
  intro word good
  dsimp only
  let s := initialBanks k word
  let B := 2*word.length+(k+4)+(routine.bound s+1)
  obtain ⟨v,hv,r,ev⟩ := routine.run s (fun _ => false)
  have tr := StructuredCalls.compiled_halt_trace ev (0 : Fin ((k+1)+3)) 0
  have cap : (pack (ListRegisterProgram.wordStore s)).length+(v+1)≤B := by
    rw [show ListRegisterProgram.wordStore s=initialBanks (k+3) word from raw word,pack_initial,List.length_append,binary_length,List.length_replicate]
    dsimp [B]; omega
  have compiled := Ssc.BitControl.tracePolynomial p tr cap
  let last : Ssc.BitControl.Control 2 (StructuredCalls.size c+1) := (none,r)
  let w := ListRegisterProgram.wordStore (routine.result s)
  have source : Run (Ssc.BitControl.table p) B (start,initialBanks (k+3) word) (v+1) (last,w) := by
    rw [←raw]
    exact compiled
  obtain ⟨t,ht,halts⟩ := ssc_tm_stack_execute (Ssc.BitControl.table p) start last word w good rfl source
  have out0 : w 0 = routine.result s 0 := ListRegisterProgram.wordStore_port _ 0
  refine ⟨t,?_,?_⟩
  · exact ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (8*(B+1)) (Nat.succ_le_succ hv)) _)
  · simpa only [out0] using halts
