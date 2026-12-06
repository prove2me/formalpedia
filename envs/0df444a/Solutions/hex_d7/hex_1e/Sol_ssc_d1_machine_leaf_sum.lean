-- Prove2me | solution 1 for ssc_d1_machine_leaf_sum
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:01.186214+00:00
-- url     : https://prove2.me/submissions/c9774009-3d89-42ec-a631-f357dfad8610

import Definitions.hex_67.hex_2e.Def_SscLeafContext
import Theorems.hex_36.hex_52.Thm_ssc_d1_machine_leaf_assignment
import Theorems.hex_24.hex_9e.Thm_ssc_tm_native_assignment_fold

open Ssc Ssc.D1 Ssc.D1.LeafProduct Ssc.D1.LeafSumMachine Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 4096
attribute [local irreducible] LeafSumMachine.term

/-- Sum the products of all edge assignments at a leaf. Vertex enumeration and
assignment enumeration multiply the transition count and share a polynomial tape. -/
theorem solution {states} (M : Machine states) : ∃ D F : ℕ,∀ {n d k q A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (rows : List (Row n I.left I.right d k)) (tail : List Bool) (E : ℕ) (s : Store LeafProduct.Size) (B : ℕ),
    let c := TapeCodec.block d k q
    let ops := RingCode.tower (t:=k) q (RingCode.bitVector (p:=q) w)
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B →
    2≤B → Fits s B → Header I w q rows tail s →
    (∀r∈rows,VertexCall.WellFormed I r.1.length r.2 ∧ VertexCall.exponent W r.2≤E) →
    s (reg 4)=c.write ops.zero → s (extra 3)=List.replicate n false →
    ∃ (t : ℕ) (out : Store LeafProduct.Size), t≤(B^D*2^E+B^F+3)*2^n ∧
      (LeafSumMachine.routine M).Returns (max (B^D) ((LeafProduct.Size+3)*(B+1)+B^F+1))
        (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      Fits out B ∧ Header I w q rows tail out ∧ out (data 0)=tail ∧ out (reg 4)=c.write (prefixSum I entry w mon q rows (2^n)) := by
  obtain ⟨D,eval⟩ := ssc_d1_machine_leaf_assignment M
  obtain ⟨F,walk⟩ := ssc_tm_native_assignment_fold counterSlots (term M)
  refine ⟨D,F,?_⟩
  intro n d k q A b W I entry ev w mon rows tail E s B c ops pos length_ wtime size big fits header proper initial zeros
  let State (j : ℕ) (t : Store LeafProduct.Size) := Fits t B ∧ Header I w q rows tail t ∧
    t (reg 4)=c.write (prefixSum I entry w mon q rows j) ∧ (0<j → t (data 0)=tail)
  have start : State 0 s := ⟨fits,header,initial,fun a=>False.elim (Nat.lt_irrefl _ a)⟩
  have work (j : ℕ) (a : Store LeafProduct.Size) (_ : j<2^n) (h : State j a)
      (sz : (a (counterSlots 0)).length=n) (rank : bitsValue (a (counterSlots 0))=j) :
      ∃ (t : ℕ) (o : Store LeafProduct.Size),t≤B^D*2^E ∧ (term M).Returns (B^D)
        (ListRegisterProgram.wordStore a) t (ListRegisterProgram.wordStore o) ∧
        o (counterSlots 0)=a (counterSlots 0) ∧ Fits o B ∧ State (j+1) (advance.proc.result o) := by
    obtain ⟨fit,cfg,acc,_⟩ := h
    obtain ⟨t,o,cost,tr,small,head,tail_,var,sum⟩ := eval I entry ev w mon rows tail E j a B pos length_ wtime size big fit cfg proper acc sz rank
    have after_ : Fits (advance.proc.result o) B := Allocation.growth counterSlots WordCounter.stable B o big small
    exact ⟨t,o,cost,tr,var,small,after_,head.copy (afterAdvance o) (advanceConfig head.config),(incRing o _).trans sum,
      fun _=>(incVertex o _).trans tail_⟩
  have sz : (s (counterSlots 0)).length=n := by change (s (extra 3)).length=n; rw [zeros,List.length_replicate]
  have num : bitsValue (s (counterSlots 0))=0 := by change bitsValue (s (extra 3))=0; rw [zeros,WordCounter.zeroValue]
  obtain ⟨t,o,cost,tr,h,_,_⟩ := walk n B (B^D) (B^D*2^E) State s big start sz num work
  exact ⟨t,o,cost,tr,h.1,h.2.1,h.2.2.2 (Nat.two_pow_pos _),h.2.2.1⟩
