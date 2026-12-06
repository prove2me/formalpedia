-- Prove2me | solution 1 for ssc_d1_reachable_leaf_machine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:19:17.335366+00:00
-- url     : https://prove2.me/submissions/90d94833-3e2b-447d-9127-d9246fb64ca2

import Definitions.hex_79.hex_cb.Def_SscReachableLeaf
import Definitions.hex_e1.hex_cb.Def_SscLeafMachine
import Theorems.hex_9a.hex_ac.Thm_ssc_d1_reachable_record_provenance
import Theorems.hex_4a.hex_4c.Thm_ssc_d1_record_time_budget
import Theorems.hex_56.hex_3f.Thm_ssc_d1_leaf_exponent
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial
import Theorems.hex_fc.hex_58.Thm_ssc_d1_machine_leaf

open Ssc Ssc.D1 Ssc.D1.ReachableLeaf Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode
open OAI.Algorithms.SubexponentialSAT

/-- Every reachable leaf has a polynomial-size frame on which the same program
computes its exact block in the global contraction time and space budgets. -/
theorem solution {states} (M : Machine states) : ∃ D : ℕ,
    ∀ {d k A b vdeg C depth p : ℕ} (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry)
    (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic) (G : PortNetwork (integralTower (wordPolynomial w) (k+1))),
    Admissible C vdeg I → I.ell=k+1 →
    FiniteCall mon d k I.s (fun v=>RingCode.bitVector (p:=v) w) (GraphRows.root k I entry w mon) I.prec depth G (p+1) →
    G.edges≤leafThreshold I.s (Nat.clog 2 I.s) →
    ∃ refs : Fin G.left ⊕ Fin G.right→VertexRecord I.left I.right d k,
      (∀i,(refs i).write.length≤VertexRecord.bitBudget I.s I.edges I.prec d k (I.left+I.right) ∧
        (refs i).ValidAt (GraphRows.root k I entry w mon).arity I.s (I.prec+64*I.edges*I.s) (G.arity i) ∧
        ∀bits,(refs i).value mon (fun v=>RingCode.bitVector (p:=v) w) (GraphRows.root k I entry w mon) bits=G.entryOf i bits) ∧
      ∀ (tail : List Bool) (a : Store LeafInstall.Size) (B : ℕ),
        (I.s+(encode I).length+2)^b≤B → 2≤B → Fits a B →
        a (LeafInstall.outer 0)=G.frameBits refs++tail → a (LeafInstall.outer 30)=NativeStack.bodyBits (encode I) →
        a (LeafInstall.outer 8)=List.ofFn w → (a (LeafInstall.outer 9)).length=k+1 → (a (LeafInstall.outer 10)).length=p+1 →
        (a (LeafInstall.outer 11)).length=I.prec →
        ∃ (t : ℕ) (out : Store LeafInstall.Size),
          (t:ℝ)≤(B:ℝ)^D*(2:ℝ)^((rate C A:ℝ)*cspExponent I.s) ∧
          (LeafMachine.routine M).Returns (B^D) (ListRegisterProgram.wordStore a) t (ListRegisterProgram.wordStore out) ∧
          LeafMachine.Result a out tail ((TapeCodec.block d k (p+1)).write (leafBlock mon d k (p+1) (RingCode.bitVector w) G)) := by
  classical
  obtain ⟨D,run⟩ := ssc_d1_machine_leaf M
  refine ⟨D,?_⟩
  intro d k A b vdeg C depth p I entry ev w mon G admiss ell reached leaf
  let root := GraphRows.root k I entry w mon
  let low := fun v=>RingCode.bitVector (p:=v) w
  have f := ssc_d1_word_polynomial (R:=ℤ) w
  have each := ssc_d1_reachable_record_provenance mon d k I.s f.2.1 low (fun v=>GraphRows.modCoeff w v f.2.2) root I.prec reached
  choose refs spec using each
  refine ⟨refs,spec,?_⟩
  intro tail a B budget large fits frame input modulus order prec initial
  have rows := allRows G refs (fun ar tag=>VertexCall.WellFormed I ar tag ∧ VertexCall.exponent (originalWidth A I.s) tag≤vertexWidth C A I.s)
    (fun i=>ssc_d1_record_time_budget C A I entry w mon _ (by have := admiss.1; omega) admiss.2.2.1 admiss.2.2.2.2.2.1 (spec i).2.1)
  obtain ⟨t,out,elapsed,tr,h⟩ := run I entry ev w mon p (vertexWidth C A I.s) G refs tail a B (fun i=>(spec i).2.2)
    rows admiss.2.1 ell (originalEnough A I.s) budget large fits frame input modulus order prec initial
  have sub := ssc_d1_leaf_exponent C A I.s G.edges admiss.1 leaf
  have scale := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) sub
  rw [Real.rpow_natCast] at scale
  have cost : (t:ℝ)≤(B:ℝ)^D*(2:ℝ)^(vertexWidth C A I.s+G.edges) := by exact_mod_cast elapsed
  exact ⟨t,out,cost.trans (mul_le_mul_of_nonneg_left scale (by positivity)),tr,h⟩
